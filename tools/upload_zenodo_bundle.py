#!/usr/bin/env python3
"""Safe streaming uploader for the Machina Mundi Zenodo LRAT proof bundle.

Uploads `work/zenodo_bundle/` to Zenodo (or Zenodo Sandbox) as a DRAFT Dataset
deposition using only the Python 3 standard library plus `curl` for constant-RAM
multi-GB streaming.

Security & safety guarantees:
  - API token is read exclusively from environment variables (`ZENODO_TOKEN`,
    or `ZENODO_SANDBOX_TOKEN` when `--sandbox` is set). Never accepted on CLI,
    never printed, never logged, and never passed in `curl` command-line args
    (passed via a 0o600 temporary curl config file removed immediately after use).
  - DRAFT ONLY: never calls `/actions/publish`. Always sets `prereserve_doi: true`
    and prints the reserved DOI and draft inspection URL for manual review.
  - Verifies local `SHA256SUMS` before any upload, checks Zenodo file-count
    (<= 100) and total-size (< 50 GB) caps, flattens nested paths cleanly with
    `ZENODO_FILENAME_MAP.json`, supports idempotent resume via `--deposition-id`,
    and asserts `remote_checksum == f"md5:{local_md5}"` and `remote_size == local_size`
    after every file upload.
"""

from __future__ import annotations

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import html
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request


ZENODO_PROD_API = "https://zenodo.org/api"
ZENODO_PROD_WEB = "https://zenodo.org"
ZENODO_SANDBOX_API = "https://sandbox.zenodo.org/api"
ZENODO_SANDBOX_WEB = "https://sandbox.zenodo.org"

ZENODO_MAX_FILES = 100
ZENODO_MAX_BYTES = 50_000_000_000  # 50 GB (decimal) free dataset cap
FILENAME_MAP_NAME = "ZENODO_FILENAME_MAP.json"
HASH_CHUNK_BYTES = 4 * 1024 * 1024  # 4 MiB streaming chunks


def format_bytes(n: int) -> str:
    """Format a byte count in decimal GB/MB/KB for human display."""
    if n >= 1_000_000_000:
        return f"{n / 1_000_000_000:.2f} GB"
    if n >= 1_000_000:
        return f"{n / 1_000_000:.2f} MB"
    if n >= 1_000:
        return f"{n / 1_000:.2f} KB"
    return f"{n} B"


def map_relative_path_to_flat_name(rel_path: str) -> str:
    """Map a bundle-relative POSIX path to a flat Zenodo bucket filename.

    Rules:
      - Root files (`README.md`, `SHA256SUMS`, `bundle_manifest.json`,
        `verify_bundle.py`) stay unchanged.
      - `theorems/<thm_id>/<file>` -> `<thm_id>__<file>`
      - Any other nested path `a/b/...` -> `a__b__...`
    """
    parts = Path(rel_path).parts
    if len(parts) == 1:
        return parts[0]
    if parts[0] == "theorems" and len(parts) == 3:
        return f"{parts[1]}__{parts[2]}"
    return "__".join(parts)


def parse_sha256sums(path: Path) -> dict[str, str]:
    """Parse standard `sha256sum` lines (`<64-hex>  <rel_path>`)."""
    entries: dict[str, str] = {}
    for lineno, raw_line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw_line.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2 or len(parts[0]) != 64:
            raise ValueError(f"Malformed SHA256SUMS line {lineno}: {raw_line!r}")
        digest = parts[0].lower()
        rel = parts[1].strip()
        if rel.startswith("./"):
            rel = rel[2:]
        if rel in entries:
            raise ValueError(f"Duplicate entry in SHA256SUMS: {rel}")
        entries[rel] = digest
    return entries


def hash_file_sha256_and_md5(path: Path) -> tuple[int, str, str]:
    """Stream a file once and return `(size_bytes, sha256_hex, md5_hex)`."""
    sha = hashlib.sha256()
    md5 = hashlib.md5()
    total = 0
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(HASH_CHUNK_BYTES)
            if not chunk:
                break
            total += len(chunk)
            sha.update(chunk)
            md5.update(chunk)
    return total, sha.hexdigest(), md5.hexdigest()


def collect_and_validate_bundle(
    bundle_dir: Path, workers: int
) -> tuple[dict, list[dict], dict]:
    """Validate local bundle structure, SHA256SUMS, sizes, and flat mapping.

    Returns `(manifest, file_records, filename_map_doc)`.
    """
    if not bundle_dir.is_dir():
        raise FileNotFoundError(f"Bundle directory not found: {bundle_dir}")

    manifest_path = bundle_dir / "bundle_manifest.json"
    sha_path = bundle_dir / "SHA256SUMS"
    if not manifest_path.is_file():
        raise FileNotFoundError(f"Missing bundle_manifest.json in {bundle_dir}")
    if not sha_path.is_file():
        raise FileNotFoundError(f"Missing SHA256SUMS in {bundle_dir}")

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    expected_sha256 = parse_sha256sums(sha_path)

    disk_files = sorted(
        p.relative_to(bundle_dir).as_posix()
        for p in bundle_dir.rglob("*")
        if p.is_file()
    )
    payload_files = [rel for rel in disk_files if rel != "SHA256SUMS"]

    expected_set = set(expected_sha256.keys())
    actual_set = set(payload_files)
    missing = sorted(expected_set - actual_set)
    unexpected = sorted(actual_set - expected_set)
    if missing:
        raise ValueError(f"Missing files listed in SHA256SUMS: {missing}")
    if unexpected:
        raise ValueError(f"Unexpected files not listed in SHA256SUMS: {unexpected}")

    # Verify flat-name uniqueness before spending time hashing.
    seen_flat: dict[str, str] = {}
    for rel in disk_files:
        flat = map_relative_path_to_flat_name(rel)
        if "/" in flat or "\\" in flat or not flat:
            raise ValueError(f"Invalid flat filename {flat!r} for {rel!r}")
        if flat == FILENAME_MAP_NAME:
            raise ValueError(f"Bundle already contains reserved file {FILENAME_MAP_NAME}")
        if flat in seen_flat:
            raise ValueError(
                f"Flat filename collision {flat!r}: {seen_flat[flat]!r} vs {rel!r}"
            )
        seen_flat[flat] = rel

    # Single-pass streaming SHA-256 + MD5 across files using threads (OpenSSL releases GIL).
    t0 = time.monotonic()
    abs_paths = [bundle_dir / rel for rel in disk_files]
    with ThreadPoolExecutor(max_workers=max(1, workers)) as pool:
        hash_results = list(pool.map(hash_file_sha256_and_md5, abs_paths))
    elapsed = time.monotonic() - t0

    file_records: list[dict] = []
    sha_mismatches: list[str] = []
    for rel, (size_bytes, sha_hex, md5_hex) in zip(disk_files, hash_results):
        if rel != "SHA256SUMS":
            exp = expected_sha256[rel]
            if sha_hex != exp:
                sha_mismatches.append(f"{rel}: expected {exp}, got {sha_hex}")
        file_records.append(
            {
                "relative_path": rel,
                "zenodo_filename": map_relative_path_to_flat_name(rel),
                "local_path": str(bundle_dir / rel),
                "size_bytes": size_bytes,
                "md5": md5_hex,
                "sha256": sha_hex,
            }
        )

    if sha_mismatches:
        raise ValueError(
            "SHA256SUMS verification failed:\n  " + "\n  ".join(sha_mismatches)
        )

    total_payload_bytes = sum(r["size_bytes"] for r in file_records)
    filename_map_doc = {
        "schema_version": 1,
        "generated_from_manifest_utc": manifest.get("generated_utc", ""),
        "description": (
            "Maps flat Zenodo bucket filenames back to their original relative paths "
            "inside the Machina Mundi LRAT proof bundle so SHA256SUMS and "
            "verify_bundle.py run without modification."
        ),
        "restore_command": (
            "python3 -c \"import json, pathlib, shutil; "
            "m = json.load(open('ZENODO_FILENAME_MAP.json')); "
            "[ (pathlib.Path(e['relative_path']).parent.mkdir(parents=True, exist_ok=True), "
            "shutil.move(e['zenodo_filename'], e['relative_path'])) "
            "for e in m['files'] if e['zenodo_filename'] != e['relative_path'] ]\""
        ),
        "bundle_file_count": len(file_records),
        "sha256sums_entry_count": len(expected_sha256),
        "total_bytes": total_payload_bytes,
        "files": [
            {
                "zenodo_filename": r["zenodo_filename"],
                "relative_path": r["relative_path"],
                "size_bytes": r["size_bytes"],
                "md5": r["md5"],
                "sha256": r["sha256"],
            }
            for r in file_records
        ],
    }

    map_bytes = (json.dumps(filename_map_doc, indent=2) + "\n").encode("utf-8")
    total_upload_files = len(file_records) + 1  # + ZENODO_FILENAME_MAP.json
    total_upload_bytes = total_payload_bytes + len(map_bytes)

    if total_upload_files > ZENODO_MAX_FILES:
        raise ValueError(
            f"Upload file count {total_upload_files} exceeds Zenodo limit ({ZENODO_MAX_FILES})"
        )
    if total_upload_bytes >= ZENODO_MAX_BYTES:
        raise ValueError(
            f"Upload size {total_upload_bytes:,} B ({format_bytes(total_upload_bytes)}) "
            f"reaches/exceeds Zenodo 50 GB cap ({ZENODO_MAX_BYTES:,} B)"
        )

    print(
        f"[OK] Validated {len(expected_sha256)} SHA256SUMS entries + SHA256SUMS "
        f"({len(file_records)} bundle files, {total_upload_files} total with "
        f"{FILENAME_MAP_NAME}; {format_bytes(total_upload_bytes)} / "
        f"{total_upload_bytes:,} B) in {elapsed:.2f}s."
    )
    return manifest, file_records, filename_map_doc


def discover_machina_mundi_links() -> list[dict[str, str]]:
    """Read upstream Machina Mundi repo URL and concept DOI (read-only) if present."""
    repo_url = "https://github.com/hipotures/machina-mundi"
    concept_doi = "10.5281/zenodo.24588312"

    mm_dir = Path(__file__).resolve().parents[2] / "machina-mundi"
    zenodo_json = mm_dir / ".zenodo.json"
    if zenodo_json.is_file():
        try:
            zdoc = json.loads(zenodo_json.read_text(encoding="utf-8"))
            for rel in zdoc.get("related_identifiers", []) or []:
                ident = str(rel.get("identifier", "")).strip()
                if ident.startswith("https://github.com/"):
                    repo_url = ident
                    break
        except (OSError, json.JSONDecodeError):
            pass

    citation_cff = mm_dir / "CITATION.cff"
    if citation_cff.is_file():
        try:
            cff_txt = citation_cff.read_text(encoding="utf-8")
            m_doi = re.search(r"10\.5281/zenodo\.\d+", cff_txt)
            if m_doi:
                concept_doi = m_doi.group(0)
        except OSError:
            pass

    links = [
        {
            "identifier": repo_url,
            "relation": "isSupplementTo",
            "resource_type": "software",
        }
    ]
    if concept_doi:
        links.append(
            {
                "identifier": concept_doi,
                "relation": "isSupplementTo",
                "resource_type": "software",
            }
        )
    return links


def verify_zero_non_stdlib_imports() -> list[str]:
    """AST-verify that this script imports ONLY Python 3 standard-library modules."""
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    mods: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                mods.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.module:
            mods.add(node.module.split(".")[0])
    non_stdlib = sorted(mods - sys.stdlib_module_names)
    if non_stdlib:
        raise RuntimeError(f"Forbidden non-stdlib imports detected: {non_stdlib}")
    return sorted(mods)


def build_zenodo_metadata(manifest: dict, total_upload_bytes: int) -> dict:
    """Build pre-filled Machina Mundi Zenodo Dataset metadata from bundle_manifest.json."""
    theorems = manifest.get("theorems", {})
    witnesses = manifest.get("witnesses", [])
    n_theorems = len(theorems)
    n_sat_theorems = sum(1 for t in theorems.values() if t.get("kind") == "sat_lrat")
    n_peeling_theorems = n_theorems - n_sat_theorems
    total_conflicts = sum(int(t.get("total_conflicts", 0)) for t in theorems.values())
    total_unsat_leaves = sum(int(t.get("jobs_unsat", 0)) for t in theorems.values())
    lrat_format = manifest.get("lrat_format", "ascii")
    compression = manifest.get("compression", "zstd-9")

    theorem_lines = []
    for idx, (tid, info) in enumerate(theorems.items(), 1):
        conflicts = int(info.get("total_conflicts", 0))
        stmt_html = html.escape(str(info.get("statement", "")))
        tid_html = html.escape(str(tid))
        gtag = f"G{idx}"
        if info.get("kind") == "sat_lrat":
            theorem_lines.append(
                f"<li><strong>{gtag}</strong> (<code>{tid_html}</code>, {conflicts:,} conflicts): {stmt_html}</li>"
            )
        else:
            n_cases = info.get("n_cases", 0)
            theorem_lines.append(
                f"<li><strong>{gtag}</strong> (<code>{tid_html}</code>, {n_cases} algebraic peeling cases): {stmt_html}</li>"
            )

    description_html = (
        "<p>Supplementary replayable LRAT proof archive for the Machina Mundi "
        "(Category B) paper <em>Machine-checked tensor rank lower bounds for small "
        "structured matrix products</em>. This archive contains "
        f"{n_theorems} theorem groups (G1&ndash;G{n_theorems}: {n_peeling_theorems} algebraic Winograd corner "
        f"peeling chain + {n_sat_theorems} SAT/LRAT theorem packages), "
        f"{total_unsat_leaves:,} checked LRAT UNSAT leaf and cube-exhaustiveness proofs, "
        f"{total_conflicts:,} total CDCL conflicts, and {len(witnesses)} exact bilinear "
        f"rank witnesses ({format_bytes(total_upload_bytes)} total; "
        f"{html.escape(str(lrat_format))} LRAT compressed with "
        f"{html.escape(str(compression))} inside per-theorem <code>proofs.tar</code> "
        "containers).</p>"
        "<ul>"
        + "".join(theorem_lines)
        + "</ul>"
        "<p><strong>Restoring directory layout &amp; zero-trust replay:</strong> "
        "Zenodo stores files in a flat bucket. Download all files into one directory, "
        "restore subdirectories using <code>ZENODO_FILENAME_MAP.json</code> "
        "(command recorded in <code>restore_command</code>), and run the standalone "
        "Python 3 stdlib verifier:<br>"
        "<code>python3 verify_bundle.py --workers 16 --lrat-check /path/to/lrat-check</code><br>"
        "Fast single-theorem smoke test (~0.8 s):<br>"
        "<code>python3 verify_bundle.py --workers 2 --only thm4_kt3_and_kk3 "
        "--lrat-check /path/to/lrat-check</code></p>"
    )

    return {
        "upload_type": "dataset",
        "title": (
            "Machine-checked LRAT proof bundle for tensor rank lower bounds "
            "of small structured matrix products"
        ),
        "creators": [
            {
                "name": "Marszałek, Andrzej",
                "orcid": "0009-0006-6148-2965",
            }
        ],
        "description": description_html,
        "license": "cc-zero",
        "prereserve_doi": True,
        "related_identifiers": discover_machina_mundi_links(),
        "keywords": [
            "tensor rank",
            "structured matrix multiplication",
            "lower bounds",
            "SAT",
            "LRAT",
            "formal verification",
            "Machina Mundi",
        ],
    }


def api_json_request(
    method: str,
    url: str,
    token: str,
    payload: dict | None = None,
    max_retries: int = 5,
) -> dict:
    """Perform a JSON request against Zenodo REST API using Python stdlib only."""
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    headers = {
        "Authorization": f"Bearer {token}",
        "Accept": "application/json",
        "User-Agent": "machina-mundi-zenodo-uploader/1.0",
    }
    if data is not None:
        headers["Content-Type"] = "application/json"

    for attempt in range(1, max_retries + 1):
        req = urllib.request.Request(url, data=data, headers=headers, method=method)
        try:
            with urllib.request.urlopen(req, timeout=60) as resp:
                body = resp.read().decode("utf-8")
                return json.loads(body) if body else {}
        except urllib.error.HTTPError as exc:
            err_body = exc.read().decode("utf-8", errors="replace")[:500]
            if exc.code in (429, 500, 502, 503, 504) and attempt < max_retries:
                wait = min(60, 2**attempt)
                print(
                    f"[WARN] {method} {url} -> HTTP {exc.code}; retrying in {wait}s "
                    f"(attempt {attempt}/{max_retries})",
                    file=sys.stderr,
                )
                time.sleep(wait)
                continue
            raise RuntimeError(
                f"Zenodo API error on {method} {url}: HTTP {exc.code}: {err_body}"
            ) from None
        except (urllib.error.URLError, TimeoutError, OSError) as exc:
            if attempt < max_retries:
                wait = min(60, 2**attempt)
                print(
                    f"[WARN] Network error on {method} {url} ({exc}); retrying in {wait}s "
                    f"(attempt {attempt}/{max_retries})",
                    file=sys.stderr,
                )
                time.sleep(wait)
                continue
            raise RuntimeError(
                f"Network error on {method} {url} after {max_retries} attempts: {exc}"
            ) from None
    raise RuntimeError(f"Exhausted retries on {method} {url}")


def normalize_md5_tag(checksum: str | None) -> str:
    """Normalize Zenodo checksum strings to `'md5:<32-lowercase-hex>'`."""
    if not checksum:
        return ""
    val = checksum.strip().lower()
    if val.startswith("md5:"):
        return val
    return f"md5:{val}"


def curl_escape_value(val: str) -> str:
    """Escape a double-quoted string for a curl `--config` file."""
    return val.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "")


def upload_file_streaming_curl(
    bucket_url: str,
    flat_name: str,
    local_path: Path,
    local_size: int,
    local_md5: str,
    token: str,
    max_retries: int = 5,
) -> dict:
    """Stream one file to Zenodo bucket API via `curl -T` and verify MD5 & size.

    The auth header is written to a 0o600 temporary curl config file so the
    token never appears in process arguments, stdout, or logs.
    """
    encoded_name = urllib.parse.quote(flat_name, safe="")
    target_url = f"{bucket_url.rstrip('/')}/{encoded_name}"
    expected_checksum = f"md5:{local_md5}"

    use_progress = sys.stderr.isatty()

    for attempt in range(1, max_retries + 1):
        cfg_fd, cfg_path_str = tempfile.mkstemp(prefix="zenodo_curl_", suffix=".cfg")
        resp_fd, resp_path_str = tempfile.mkstemp(prefix="zenodo_resp_", suffix=".json")
        os.close(resp_fd)
        try:
            os.chmod(cfg_path_str, 0o600)
            with os.fdopen(cfg_fd, "w", encoding="utf-8") as cfg:
                cfg.write(
                    f'header = "Authorization: Bearer {curl_escape_value(token)}"\n'
                )
                cfg.write('header = "Content-Type: application/octet-stream"\n')
                cfg.write('header = "Accept: application/json"\n')
                cfg.write('user-agent = "machina-mundi-zenodo-uploader/1.0"\n')

            cmd = [
                "curl",
                "--http1.1",
                "--fail-with-body",
                "--config",
                cfg_path_str,
                "--upload-file",
                str(local_path),
                "--connect-timeout",
                "30",
                "--speed-limit",
                "1024",
                "--speed-time",
                "120",
                "--output",
                resp_path_str,
                "--write-out",
                "%{http_code}",
            ]
            if use_progress:
                cmd.append("--progress-bar")
            else:
                cmd.extend(["--silent", "--show-error"])
            cmd.append(target_url)

            proc = subprocess.run(
                cmd,
                stdout=subprocess.PIPE,
                stderr=None,  # stream progress/errors directly to terminal stderr
                text=True,
                check=False,
            )

            http_code_str = (proc.stdout or "").strip()
            http_code = int(http_code_str) if http_code_str.isdigit() else 0
            resp_body = Path(resp_path_str).read_text(encoding="utf-8", errors="replace")

            if proc.returncode == 0 and 200 <= http_code < 300:
                try:
                    resp_json = json.loads(resp_body)
                except json.JSONDecodeError as exc:
                    raise RuntimeError(
                        f"Invalid JSON returned by bucket PUT for {flat_name}: {exc}"
                    ) from None

                remote_checksum = str(resp_json.get("checksum", "")).strip().lower()
                remote_size = int(resp_json.get("size", -1))

                if remote_checksum != expected_checksum:
                    raise RuntimeError(
                        f"MD5 mismatch after uploading {flat_name}: "
                        f"remote={remote_checksum!r} != local={expected_checksum!r}"
                    )
                if remote_size != local_size:
                    raise RuntimeError(
                        f"Size mismatch after uploading {flat_name}: "
                        f"remote={remote_size} != local={local_size}"
                    )
                return resp_json

            # Non-retryable client/auth/quota errors: abort immediately.
            if http_code in (400, 401, 403, 404, 405, 413, 422):
                raise RuntimeError(
                    f"Non-retryable HTTP {http_code} uploading {flat_name}: "
                    f"{resp_body[:500]}"
                )

            if attempt < max_retries:
                wait = min(60, 2**attempt)
                print(
                    f"[WARN] Upload failed for {flat_name} (curl rc={proc.returncode}, "
                    f"HTTP {http_code}); retrying in {wait}s "
                    f"(attempt {attempt}/{max_retries})",
                    file=sys.stderr,
                )
                time.sleep(wait)
                continue

            raise RuntimeError(
                f"Upload failed for {flat_name} after {max_retries} attempts "
                f"(curl rc={proc.returncode}, HTTP {http_code}): {resp_body[:500]}"
            )
        finally:
            for p in (cfg_path_str, resp_path_str):
                try:
                    os.unlink(p)
                except OSError:
                    pass

    raise RuntimeError(f"Exhausted retries uploading {flat_name}")


def get_remote_files_map(deposition: dict) -> dict[str, tuple[str, int]]:
    """Return `{filename: ('md5:<hex>', size_bytes)}` from a deposition object."""
    remote: dict[str, tuple[str, int]] = {}
    for entry in deposition.get("files", []) or []:
        fname = entry.get("filename") or entry.get("key")
        if not fname:
            continue
        checksum = normalize_md5_tag(entry.get("checksum"))
        size = int(entry.get("filesize", entry.get("size", -1)))
        remote[fname] = (checksum, size)
    return remote


def main() -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Safe streaming uploader for the Machina Mundi LRAT proof bundle "
            "(DRAFT ONLY — never auto-publishes)."
        )
    )
    parser.add_argument(
        "--bundle",
        type=Path,
        default=Path("work/zenodo_bundle"),
        help="Path to local Zenodo proof bundle directory (default: work/zenodo_bundle)",
    )
    parser.add_argument(
        "--sandbox",
        action="store_true",
        help=(
            "Target Zenodo Sandbox (https://sandbox.zenodo.org/api) using "
            "ZENODO_SANDBOX_TOKEN instead of production ZENODO_TOKEN."
        ),
    )
    parser.add_argument(
        "--deposition-id",
        type=int,
        default=None,
        help=(
            "Attach to an existing UNSUBMITTED draft deposition ID to resume "
            "uploads (skips files whose remote MD5 & size already match)."
        ),
    )
    parser.add_argument(
        "--update-metadata",
        action="store_true",
        help="When used with --deposition-id, also overwrite draft metadata from bundle_manifest.json.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help=(
            "Validate local bundle, SHA256SUMS, file count (<= 100), and size (< 50 GB), "
            "and print the exact Zenodo metadata JSON without making any network calls."
        ),
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=min(8, os.cpu_count() or 4),
        help="Parallel hashing threads for SHA256SUMS + MD5 pre-check (default: min(8, cpu_count))",
    )
    parser.add_argument(
        "--max-retries",
        type=int,
        default=5,
        help="Maximum retry attempts with exponential backoff on transient errors (default: 5)",
    )
    args = parser.parse_args()

    bundle_dir = args.bundle.resolve()
    api_base = ZENODO_SANDBOX_API if args.sandbox else ZENODO_PROD_API
    web_base = ZENODO_SANDBOX_WEB if args.sandbox else ZENODO_PROD_WEB
    token_env = "ZENODO_SANDBOX_TOKEN" if args.sandbox else "ZENODO_TOKEN"

    # 1. Local validation & single-pass SHA-256 + MD5 computation.
    manifest, file_records, filename_map_doc = collect_and_validate_bundle(
        bundle_dir, workers=args.workers
    )

    map_json_bytes = (json.dumps(filename_map_doc, indent=2) + "\n").encode("utf-8")
    map_md5 = hashlib.md5(map_json_bytes).hexdigest()
    map_sha256 = hashlib.sha256(map_json_bytes).hexdigest()
    total_upload_bytes = filename_map_doc["total_bytes"] + len(map_json_bytes)

    metadata = build_zenodo_metadata(manifest, total_upload_bytes)

    # Order uploads: small files first (fail fast on any auth/quota issue), then large tars.
    upload_plan = sorted(file_records, key=lambda r: (r["size_bytes"], r["zenodo_filename"]))

    if args.dry_run:
        stdlib_mods = verify_zero_non_stdlib_imports()
        curl_path = shutil.which("curl")
        print(f"[DRY-RUN] Stdlib imports:  {len(stdlib_mods)} stdlib modules (0 third-party)")
        print(f"[DRY-RUN] Target API:      {api_base}")
        print(f"[DRY-RUN] Token env var:   {token_env} (not required for --dry-run)")
        print(f"[DRY-RUN] curl binary:     {curl_path or 'NOT FOUND'}")
        print(
            f"[DRY-RUN] Files to upload: {len(upload_plan) + 1} / {ZENODO_MAX_FILES} "
            f"({len(upload_plan)} bundle files + {FILENAME_MAP_NAME})"
        )
        print(
            f"[DRY-RUN] Total size:      {format_bytes(total_upload_bytes)} "
            f"({total_upload_bytes:,} B) < {format_bytes(ZENODO_MAX_BYTES)}"
        )
        print("\n[DRY-RUN] Flattened upload plan (ascending size):")
        print(
            f"  {'ZENODO FILENAME':<44} {'SIZE':>11}  {'MD5':<32}  SOURCE RELATIVE PATH"
        )
        print(
            f"  {FILENAME_MAP_NAME:<44} {format_bytes(len(map_json_bytes)):>11}  "
            f"{map_md5}  (generated in-memory)"
        )
        for rec in upload_plan:
            print(
                f"  {rec['zenodo_filename']:<44} {format_bytes(rec['size_bytes']):>11}  "
                f"{rec['md5']}  {rec['relative_path']}"
            )
        print("\n[DRY-RUN] Zenodo deposition metadata JSON:")
        print(json.dumps({"metadata": metadata}, indent=2, ensure_ascii=False))
        print("\n[DRY-RUN] PASS — zero network calls made.")
        return 0

    # 2. Live upload prerequisites: curl + token from env ONLY.
    if not shutil.which("curl"):
        print("[ERROR] `curl` not found in PATH; required for streaming uploads.", file=sys.stderr)
        return 2

    token = os.environ.get(token_env, "").strip()
    if not token:
        print(
            f"[ERROR] Environment variable {token_env} is not set or empty.\n"
            f"Export your Zenodo API token with `deposit:write` scope:\n"
            f"  export {token_env}='<your-token>'",
            file=sys.stderr,
        )
        return 2

    # 3. Create new draft deposition or attach to existing draft.
    if args.deposition_id is None:
        print(f"[INFO] Creating new DRAFT deposition on {api_base} ...")
        dep = api_json_request(
            "POST",
            f"{api_base}/deposit/depositions",
            token=token,
            payload={"metadata": metadata},
            max_retries=args.max_retries,
        )
        dep_id = int(dep["id"])
        print(f"[OK] Created DRAFT deposition ID {dep_id}.")
    else:
        dep_id = args.deposition_id
        print(f"[INFO] Fetching existing deposition ID {dep_id} on {api_base} ...")
        dep = api_json_request(
            "GET",
            f"{api_base}/deposit/depositions/{dep_id}",
            token=token,
            max_retries=args.max_retries,
        )
        if dep.get("submitted"):
            print(
                f"[ERROR] Deposition {dep_id} is already PUBLISHED/SUBMITTED; "
                "refusing to modify.",
                file=sys.stderr,
            )
            return 2
        if args.update_metadata:
            print(f"[INFO] Updating metadata on DRAFT deposition {dep_id} ...")
            dep = api_json_request(
                "PUT",
                f"{api_base}/deposit/depositions/{dep_id}",
                token=token,
                payload={"metadata": metadata},
                max_retries=args.max_retries,
            )

    bucket_url = (dep.get("links") or {}).get("bucket")
    if not bucket_url:
        print(
            f"[ERROR] Deposition {dep_id} response did not include `links.bucket`.",
            file=sys.stderr,
        )
        return 2

    reserved_doi = (
        (dep.get("metadata") or {}).get("prereserve_doi") or {}
    ).get("doi", "<unknown>")
    draft_url = (dep.get("links") or {}).get("html") or f"{web_base}/uploads/{dep_id}"
    remote_files = get_remote_files_map(dep)

    print(f"[INFO] Draft ID:      {dep_id}")
    print(f"[INFO] Reserved DOI:  {reserved_doi}")
    print(f"[INFO] Draft URL:     {draft_url}")
    print(f"[INFO] Existing remote files: {len(remote_files)}")

    # 4. Upload ZENODO_FILENAME_MAP.json first from a temporary file (never mutates bundle_dir).
    uploaded_count = 0
    skipped_count = 0
    total_to_process = len(upload_plan) + 1

    map_fd, map_tmp_str = tempfile.mkstemp(prefix="zenodo_map_", suffix=".json")
    try:
        with os.fdopen(map_fd, "wb") as fh:
            fh.write(map_json_bytes)
        map_tmp_path = Path(map_tmp_str)

        all_items = [
            {
                "zenodo_filename": FILENAME_MAP_NAME,
                "local_path": map_tmp_path,
                "size_bytes": len(map_json_bytes),
                "md5": map_md5,
                "sha256": map_sha256,
            }
        ] + [
            {
                "zenodo_filename": r["zenodo_filename"],
                "local_path": Path(r["local_path"]),
                "size_bytes": r["size_bytes"],
                "md5": r["md5"],
                "sha256": r["sha256"],
            }
            for r in upload_plan
        ]

        t_start = time.monotonic()
        for idx, item in enumerate(all_items, 1):
            fname = item["zenodo_filename"]
            size_b = item["size_bytes"]
            md5_hex = item["md5"]
            exp_md5 = f"md5:{md5_hex}"

            if fname in remote_files:
                r_md5, r_size = remote_files[fname]
                if r_md5 == exp_md5 and r_size == size_b:
                    print(
                        f"[{idx:02d}/{total_to_process:02d}] SKIP  {fname} "
                        f"({format_bytes(size_b)}, {exp_md5} already verified)"
                    )
                    skipped_count += 1
                    continue
                print(
                    f"[{idx:02d}/{total_to_process:02d}] RE-UPLOAD {fname} "
                    f"(remote {r_md5}/{r_size} != local {exp_md5}/{size_b})"
                )

            print(
                f"[{idx:02d}/{total_to_process:02d}] PUT   {fname} "
                f"({format_bytes(size_b)}, {exp_md5}) ..."
            )
            t_file = time.monotonic()
            upload_file_streaming_curl(
                bucket_url=bucket_url,
                flat_name=fname,
                local_path=item["local_path"],
                local_size=size_b,
                local_md5=md5_hex,
                token=token,
                max_retries=args.max_retries,
            )
            dt = time.monotonic() - t_file
            rate = (size_b / 1_000_000 / dt) if dt > 0 else 0.0
            print(
                f"[{idx:02d}/{total_to_process:02d}] OK    {fname} "
                f"verified ({exp_md5}, {size_b:,} B in {dt:.1f}s, {rate:.1f} MB/s)"
            )
            uploaded_count += 1
    finally:
        try:
            os.unlink(map_tmp_str)
        except OSError:
            pass

    total_wall = time.monotonic() - t_start
    print("\n" + "=" * 72)
    print("ZENODO DRAFT UPLOAD COMPLETE (NOT PUBLISHED — MANUAL REVIEW REQUIRED)")
    print("=" * 72)
    print(f"Environment:     {'SANDBOX' if args.sandbox else 'PRODUCTION'}")
    print(f"Deposition ID:   {dep_id}")
    print(f"Files uploaded:  {uploaded_count} | skipped (resume): {skipped_count} | total: {total_to_process}")
    print(f"Total size:      {format_bytes(total_upload_bytes)} ({total_upload_bytes:,} B)")
    print(f"Elapsed wall:    {total_wall:.1f}s")
    print(f"Reserved DOI:    {reserved_doi}")
    print(f"Draft URL:       {draft_url}")
    print("\nNext steps (manual):")
    print(f"  1. Inspect the draft in your browser: {draft_url}")
    print("  2. Paste the reserved DOI into paper/paper.tex:")
    print(f"       \\newcommand{{\\zenododatasetdoi}}{{{reserved_doi}}}")
    print("  3. Publish the draft manually from the Zenodo web UI when ready.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

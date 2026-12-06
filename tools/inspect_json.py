#!/usr/bin/env python3
"""Safe JSON/JSONL schema and key-level summary inspector.

Avoids dumping large JSON payloads into stdout/context.
Examples:
  python3 tools/inspect_json.py runs/.../results/phase1_falsification.json
  python3 tools/inspect_json.py data.json --path summary.targets --depth 3
  python3 tools/inspect_json.py sweep.jsonl --jsonl --max-lines 5
"""

import argparse
import json
import os
import re
import sys
from typing import Any


def resolve_path(obj: Any, path: str) -> Any:
    if not path:
        return obj
    cur = obj
    tokens = re.findall(r"[^.\[\]]+|\[\d+\]", path)
    for tok in tokens:
        if tok.startswith("[") and tok.endswith("]"):
            idx = int(tok[1:-1])
            cur = cur[idx]
        else:
            cur = cur[tok]
    return cur


def summarize(obj: Any, depth: int, max_items: int, max_str: int, level: int = 0) -> Any:
    if isinstance(obj, dict):
        if level >= depth:
            return f"<dict len={len(obj)} keys={list(obj.keys())[:max_items]}>"
        out = {}
        keys = list(obj.keys())
        for k in keys[:max_items]:
            out[k] = summarize(obj[k], depth, max_items, max_str, level + 1)
        if len(keys) > max_items:
            out["__truncated_keys__"] = len(keys) - max_items
        return out
    if isinstance(obj, list):
        if len(obj) == 0:
            return []
        if level >= depth:
            elem_types = sorted({type(x).__name__ for x in obj[:50]})
            return f"<list len={len(obj)} types={elem_types}>"
        # Compact numeric vector summary
        if len(obj) > max_items and all(isinstance(x, (int, float)) for x in obj[:20]):
            return f"<numeric_list len={len(obj)} head={obj[:4]}>"
        items = [summarize(x, depth, max_items, max_str, level + 1) for x in obj[:max_items]]
        if len(obj) > max_items:
            items.append(f"... ({len(obj) - max_items} more items)")
        return items
    if isinstance(obj, str) and len(obj) > max_str:
        return obj[:max_str] + f"... <str len={len(obj)}>"
    return obj


def main() -> int:
    parser = argparse.ArgumentParser(description="Summarize large JSON/JSONL files safely.")
    parser.add_argument("file", help="Path to JSON or JSONL file")
    parser.add_argument("--path", default="", help="Dot/bracket path to inspect (e.g. results[0].metrics)")
    parser.add_argument("--depth", type=int, default=2, help="Max nesting depth to expand (default: 2)")
    parser.add_argument("--max-items", type=int, default=12, help="Max dict keys or list items per level")
    parser.add_argument("--max-str", type=int, default=120, help="Max string length before truncation")
    parser.add_argument("--jsonl", action="store_true", help="Treat file as newline-delimited JSONL")
    parser.add_argument("--max-lines", type=int, default=5, help="Max JSONL lines to summarize")
    args = parser.parse_args()

    if not os.path.exists(args.file):
        print(f"ERROR: file not found: {args.file}", file=sys.stderr)
        return 1

    size_bytes = os.path.getsize(args.file)
    print(f"FILE: {args.file} ({size_bytes:,} bytes)")

    if args.jsonl or args.file.endswith(".jsonl"):
        total_lines = 0
        samples = []
        with open(args.file, "r", encoding="utf-8") as fh:
            for line in fh:
                line = line.strip()
                if not line:
                    continue
                total_lines += 1
                if len(samples) < args.max_lines:
                    obj = json.loads(line)
                    obj = resolve_path(obj, args.path)
                    samples.append(summarize(obj, args.depth, args.max_items, args.max_str))
        print(f"JSONL_LINES: {total_lines}")
        print(json.dumps(samples, indent=2))
        return 0

    with open(args.file, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    target = resolve_path(data, args.path)
    summary = summarize(target, args.depth, args.max_items, args.max_str)
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

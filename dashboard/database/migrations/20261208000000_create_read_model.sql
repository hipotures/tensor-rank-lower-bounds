-- Read-model schema. SQLite here is a rebuildable cache: deleting the DB file
-- and restarting re-ingests every run from its append-only JSONL files.
--
-- Hybrid layout: each ingested table keeps a few indexed "hot" columns plus the
-- full original JSONL line in `payload_json`, so any field added to the producer
-- later is chartable immediately via json_extract(payload_json, '$.field').

CREATE TABLE runs (
    id            TEXT PRIMARY KEY,          -- logical run id (label), never a host path
    label         TEXT NOT NULL,
    path          TEXT NOT NULL,             -- source directory as configured on this host
    last_seen_ts  TEXT,
    generation    INTEGER NOT NULL DEFAULT 0, -- bumped whenever any source file is reset
    data_rev      INTEGER NOT NULL DEFAULT 0  -- bumped whenever new rows are committed
);

CREATE TABLE ingest_offsets (
    run_id       TEXT NOT NULL,
    file_path    TEXT NOT NULL,              -- relative file name inside the run directory
    inode        INTEGER NOT NULL,
    byte_offset  INTEGER NOT NULL,
    generation   INTEGER NOT NULL DEFAULT 0,
    PRIMARY KEY (run_id, file_path)
);

CREATE TABLE status_snapshots (
    id           INTEGER PRIMARY KEY AUTOINCREMENT,
    run_id       TEXT NOT NULL,
    file_path    TEXT NOT NULL,
    target_id    TEXT,
    ts           TEXT NOT NULL,
    ts_epoch     INTEGER NOT NULL,
    state        TEXT,
    payload_json TEXT NOT NULL
);
CREATE INDEX ix_status_rt ON status_snapshots (run_id, target_id, ts_epoch);
CREATE INDEX ix_status_id ON status_snapshots (run_id, id);
CREATE INDEX ix_status_file ON status_snapshots (run_id, file_path);

CREATE TABLE verified_leaves (
    id           INTEGER PRIMARY KEY AUTOINCREMENT,
    run_id       TEXT NOT NULL,
    file_path    TEXT NOT NULL,
    target_id    TEXT,
    ts           TEXT NOT NULL,
    ts_epoch     INTEGER NOT NULL,
    branch_id    INTEGER,
    rec_level    INTEGER,
    arm_id       TEXT,
    cpu_sec      REAL,
    payload_json TEXT NOT NULL
);
CREATE INDEX ix_verified_rt ON verified_leaves (run_id, target_id, ts_epoch);
CREATE INDEX ix_verified_id ON verified_leaves (run_id, id);
CREATE INDEX ix_verified_file ON verified_leaves (run_id, file_path);

CREATE TABLE recubes (
    id           INTEGER PRIMARY KEY AUTOINCREMENT,
    run_id       TEXT NOT NULL,
    file_path    TEXT NOT NULL,
    target_id    TEXT,
    ts           TEXT NOT NULL,
    ts_epoch     INTEGER NOT NULL,
    branch_id    INTEGER,
    rec_level    INTEGER,
    n_cubes      INTEGER,
    reason       TEXT,
    payload_json TEXT NOT NULL
);
CREATE INDEX ix_recubes_rt ON recubes (run_id, target_id, ts_epoch);
CREATE INDEX ix_recubes_id ON recubes (run_id, id);
CREATE INDEX ix_recubes_file ON recubes (run_id, file_path);

CREATE TABLE controller_events (
    id           INTEGER PRIMARY KEY AUTOINCREMENT,
    run_id       TEXT NOT NULL,
    file_path    TEXT NOT NULL,
    target_id    TEXT,
    ts           TEXT NOT NULL,
    ts_epoch     INTEGER NOT NULL,
    event        TEXT,
    arm_id       TEXT,
    rec_level    INTEGER,
    payload_json TEXT NOT NULL
);
CREATE INDEX ix_events_rt ON controller_events (run_id, target_id, ts_epoch);
CREATE INDEX ix_events_id ON controller_events (run_id, id);
CREATE INDEX ix_events_file ON controller_events (run_id, file_path);
CREATE INDEX ix_events_kind ON controller_events (run_id, target_id, event, ts_epoch);

CREATE TABLE controller_refits (
    id           INTEGER PRIMARY KEY AUTOINCREMENT,
    run_id       TEXT NOT NULL,
    file_path    TEXT NOT NULL,
    target_id    TEXT,
    ts           TEXT NOT NULL,
    ts_epoch     INTEGER NOT NULL,
    tier_status  TEXT,
    payload_json TEXT NOT NULL
);
CREATE INDEX ix_refits_rt ON controller_refits (run_id, target_id, ts_epoch);
CREATE INDEX ix_refits_id ON controller_refits (run_id, id);
CREATE INDEX ix_refits_file ON controller_refits (run_id, file_path);

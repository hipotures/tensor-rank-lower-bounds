//! Application services: SQLite pool, JSONL ingestor, read-model queries.

pub mod db;
pub mod ingest;
pub mod read_model;

use sqlx::SqlitePool;

use crate::settings::Settings;

/// Shared state, registered in the Laravel container and injected into handlers
/// with `Inject<AppState>`.
#[derive(Clone)]
pub struct AppState {
    pub pool: SqlitePool,
    pub settings: Settings,
}

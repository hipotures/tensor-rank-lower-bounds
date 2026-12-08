//! Process wiring: open DB, start the ingest poller, serve the Laravel router
//! with graceful shutdown, then checkpoint the WAL.

use anyhow::{Context, Result};
use tokio::sync::watch;

use crate::services::{AppState, db, ingest};
use crate::settings::Settings;

/// Build the HTTP router for a state (used by `main` and by tests).
pub async fn router(state: AppState) -> Result<axum::Router> {
    let app = crate::app::configure(state).try_create().map_err(|e| anyhow::anyhow!("{e}"))?;
    app.boot().await.map_err(|e| anyhow::anyhow!("{e}"))?;
    Ok(app.into_router())
}

async fn shutdown_signal() {
    let ctrl_c = async {
        let _ = tokio::signal::ctrl_c().await;
    };
    #[cfg(unix)]
    let term = async {
        if let Ok(mut s) = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate()) {
            s.recv().await;
        }
    };
    #[cfg(not(unix))]
    let term = std::future::pending::<()>();
    tokio::select! { _ = ctrl_c => {}, _ = term => {} }
}

pub async fn serve(settings: Settings) -> Result<()> {
    let pool = db::open(&settings.db).await?;
    // First ingest before accepting requests, so the first page load has data.
    let st = ingest::poll_once(&pool, &settings).await;
    eprintln!(
        "frontier-dash: db={} runs={} initial_rows={} listening on http://{}",
        settings.db.display(),
        settings.discover_runs().len(),
        st.rows,
        settings.bind
    );

    let (stop_tx, stop_rx) = watch::channel(false);
    let poller = tokio::spawn(ingest::run_poller(pool.clone(), settings.clone(), stop_rx));

    let router = router(AppState { pool: pool.clone(), settings: settings.clone() }).await?;
    let listener = tokio::net::TcpListener::bind(settings.bind)
        .await
        .with_context(|| format!("binding {}", settings.bind))?;
    axum::serve(listener, router.into_make_service_with_connect_info::<std::net::SocketAddr>())
        .with_graceful_shutdown(shutdown_signal())
        .await?;

    let _ = stop_tx.send(true);
    let _ = poller.await;
    db::checkpoint_and_close(&pool).await;
    eprintln!("frontier-dash: shut down cleanly (WAL checkpointed)");
    Ok(())
}

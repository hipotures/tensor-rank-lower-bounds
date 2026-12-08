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

    let (stop_tx, stop_rx) = watch::channel(false);
    let poller = tokio::spawn(ingest::run_poller(pool.clone(), settings.clone(), stop_rx));

    let router = router(AppState { pool: pool.clone(), settings: settings.clone() }).await?;
    let listener = tokio::net::TcpListener::bind(settings.bind)
        .await
        .with_context(|| format!("binding {}", settings.bind))?;
    let bound = listener.local_addr()?;
    eprintln!(
        "frontier-dash: db={} runs={} initial_rows={} listening on {bound}",
        settings.db.display(),
        settings.discover_runs().len(),
        st.rows,
    );
    if let Some((root, is_dir)) = settings.runs_root_status() {
        if !is_dir {
            eprintln!(
                "frontier-dash: WARNING: --runs-root {} is not an existing directory; no runs will be discovered until it exists",
                root.display()
            );
        } else if settings.discover_runs().is_empty() {
            eprintln!(
                "frontier-dash: WARNING: no run directories (state.json, status_history.jsonl or verified_*.jsonl) under --runs-root {}",
                root.display()
            );
        }
    }
    let lan: Vec<std::net::IpAddr> = if_addrs::get_if_addrs()
        .unwrap_or_default()
        .into_iter()
        .filter(|i| !is_virtual_iface(&i.name))
        .map(|i| i.ip())
        .collect();
    for url in open_urls(bound, &lan, settings.auth_token.as_deref()) {
        eprintln!("  open: {url}");
    }
    axum::serve(listener, router.into_make_service_with_connect_info::<std::net::SocketAddr>())
        .with_graceful_shutdown(shutdown_signal())
        .await?;

    let _ = stop_tx.send(true);
    let _ = poller.await;
    db::checkpoint_and_close(&pool).await;
    eprintln!("frontier-dash: shut down cleanly (WAL checkpointed)");
    Ok(())
}

/// Container/bridge interfaces are not reachable from a phone on the LAN.
fn is_virtual_iface(name: &str) -> bool {
    ["docker", "veth", "br-", "virbr", "lo"].iter().any(|p| name.starts_with(p))
}

/// Clickable start URLs: loopback first, then every IPv4 address when bound to all interfaces.
/// With a token, each URL carries `?token=` (it is swapped for an HttpOnly cookie and removed
/// from the address bar on first load).
pub fn open_urls(bound: std::net::SocketAddr, lan: &[std::net::IpAddr], token: Option<&str>) -> Vec<String> {
    use std::net::{IpAddr, Ipv4Addr};
    let mut hosts: Vec<IpAddr> = Vec::new();
    if bound.ip().is_unspecified() {
        hosts.push(IpAddr::V4(Ipv4Addr::LOCALHOST));
        hosts.extend(lan.iter().copied().filter(|ip| ip.is_ipv4() && !ip.is_loopback()));
    } else {
        hosts.push(bound.ip());
    }
    let query = token.map(|t| format!("?token={}", crate::http::middleware::auth::percent_encode(t))).unwrap_or_default();
    hosts
        .into_iter()
        .map(|ip| format!("http://{}/{query}", std::net::SocketAddr::new(ip, bound.port())))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn open_urls_list_lan_addresses_with_encoded_token() {
        let lan = ["127.0.0.1".parse().unwrap(), "192.0.2.10".parse().unwrap(), "::1".parse().unwrap()];
        let urls = open_urls("0.0.0.0:8787".parse().unwrap(), &lan, Some("a b+c"));
        assert_eq!(urls, ["http://127.0.0.1:8787/?token=a%20b%2Bc", "http://192.0.2.10:8787/?token=a%20b%2Bc"]);
        let urls = open_urls("127.0.0.1:9000".parse().unwrap(), &lan, None);
        assert_eq!(urls, ["http://127.0.0.1:9000/"]);
    }
}

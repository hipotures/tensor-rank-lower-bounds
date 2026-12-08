//! Application configuration (Laravel Rust's `src/app.rs` convention).

use laravel::foundation::ApplicationBuilder;
use laravel::http::middleware::TrustHosts;
use laravel::prelude::*;

use crate::http::middleware::require_token;
use crate::routes;
use crate::services::AppState;

pub fn configure(state: AppState) -> ApplicationBuilder {
    Application::configure()
        .with_services(move |app| {
            app.instance(state);
        })
        .with_routing(|routing, _| {
            routing
                .routes(routes::web::routes)
                .api(routes::api::routes)
                // Embedded static assets (ECharts, theme, app JS/CSS) at ./vendor/frontier-dash/...
                .assets("frontier-dash", laravel::embed!("assets"));
        })
        .with_middleware(|middleware, _| {
            // Served on arbitrary hosts/IPs and behind reverse proxies: no Host allow-list.
            middleware.remove::<TrustHosts>();
            middleware.append(require_token);
        })
}

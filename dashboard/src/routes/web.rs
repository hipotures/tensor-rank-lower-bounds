use laravel::prelude::*;

use crate::http::handlers::ui;

/// Page routes. Registered without the `web` group: the dashboard is stateless
/// (no sessions, no CSRF, no APP_KEY needed).
pub fn routes(route: &mut Router) {
    route.get("/", ui::index);
}

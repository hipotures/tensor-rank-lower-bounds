use laravel::prelude::*;

use crate::http::handlers::api;

/// JSON API, mounted under `/api`.
pub fn routes(route: &mut Router) {
    route.get("/runs", api::runs);
    route.get("/runs/{run_id}/snapshot", api::snapshot);
    route.get("/runs/{run_id}/diff", api::diff);
}

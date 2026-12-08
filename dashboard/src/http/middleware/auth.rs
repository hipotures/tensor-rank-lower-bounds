//! Optional shared-token protection for exposing the dashboard beyond localhost.
//!
//! Accepted credentials: `Authorization: Bearer <token>`, or the HttpOnly cookie
//! set by visiting `./?token=<token>` once (the token is then stripped from the
//! URL with a relative redirect, so it works behind any reverse-proxy subpath).

use laravel::cookie::{Cookie, SameSite};
use laravel::http::{Next, Request, Response, middleware};
use laravel::prelude::*;

use crate::services::AppState;

pub const COOKIE: &str = "frontier_dash_token";

/// Constant-time string comparison.
fn same(a: &str, b: &str) -> bool {
    a.len() == b.len() && a.bytes().zip(b.bytes()).fold(0u8, |acc, (x, y)| acc | (x ^ y)) == 0
}

fn query_token(full_url: &str) -> Option<String> {
    let q = full_url.split_once('?')?.1;
    q.split('&').find_map(|kv| kv.strip_prefix("token=")).map(|v| v.replace("%2B", "+").replace("%2F", "/").replace("%3D", "="))
}

#[middleware]
pub async fn require_token(state: Inject<AppState>, request: Request, next: Next) -> Response {
    let Some(expected) = state.settings.auth_token.clone() else {
        return next.run(request).await;
    };
    if request.bearer_token().is_some_and(|t| same(t, &expected))
        || request.cookie(COOKIE).is_some_and(|c| same(&c, &expected))
    {
        return next.run(request).await;
    }
    if let Some(t) = query_token(&request.full_url())
        && same(&t, &expected)
    {
        let secure = request.is_secure();
        return "".with_status(StatusCode::SEE_OTHER).with_header("location", "./").with_cookie(
            Cookie::new(COOKIE, expected).http_only(true).same_site(SameSite::Strict).secure(secure),
        );
    }
    Json(serde_json::json!({ "error": "unauthorized" })).with_status(StatusCode::UNAUTHORIZED)
}

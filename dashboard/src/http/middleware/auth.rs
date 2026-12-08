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
    q.split('&').find_map(|kv| kv.strip_prefix("token=")).map(percent_decode)
}

/// RFC 3986 unreserved characters pass through; everything else becomes `%XX`.
/// Used for `?token=` links and for the cookie value, so any token string is safe.
pub fn percent_encode(s: &str) -> String {
    s.bytes()
        .map(|b| match b {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'~' => (b as char).to_string(),
            _ => format!("%{b:02X}"),
        })
        .collect()
}

/// Inverse of [`percent_encode`]; also maps the form-encoding `+` to a space.
pub fn percent_decode(s: &str) -> String {
    let b = s.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        let hex = |c: u8| (c as char).to_digit(16).map(|d| d as u8);
        match b[i] {
            b'%' if i + 2 < b.len() => {
                if let (Some(h), Some(l)) = (hex(b[i + 1]), hex(b[i + 2])) {
                    out.push(h * 16 + l);
                    i += 3;
                    continue;
                }
                out.push(b'%');
            }
            b'+' => out.push(b' '),
            c => out.push(c),
        }
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

#[middleware]
pub async fn require_token(state: Inject<AppState>, request: Request, next: Next) -> Response {
    let Some(expected) = state.settings.auth_token.clone() else {
        return next.run(request).await;
    };
    if request.bearer_token().is_some_and(|t| same(t, &expected))
        || request.cookie(COOKIE).is_some_and(|c| same(&c, &percent_encode(&expected)))
    {
        return next.run(request).await;
    }
    if let Some(t) = query_token(&request.full_url())
        && same(&t, &expected)
    {
        let secure = request.is_secure();
        return "".with_status(StatusCode::SEE_OTHER).with_header("location", "./").with_cookie(
            Cookie::new(COOKIE, percent_encode(&expected)).http_only(true).same_site(SameSite::Strict).secure(secure),
        );
    }
    Json(serde_json::json!({
        "error": "unauthorized",
        "hint": "open one of the `open:` URLs printed by frontier-dash at startup (they carry ?token=)",
    }))
    .with_status(StatusCode::UNAUTHORIZED)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn percent_round_trip() {
        for t in ["0f3a9c", "tok en+1", "a/b=c%d", "zażółć", "%", "%4", "x%zz"] {
            assert_eq!(percent_decode(&percent_encode(t)), t, "{t}");
        }
        assert_eq!(query_token("http://h/?a=1&token=a%20b%2Bc").as_deref(), Some("a b+c"));
        assert_eq!(percent_decode("bad%zz%4"), "bad%zz%4");
    }
}

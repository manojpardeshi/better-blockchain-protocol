//! Validate standby heartbeat targets before they can influence dead-man observations.

use axum::http::Uri;

/// The built-in heartbeat client accepts only root `http://` or `https://` origins with explicit
/// ports. (An `https://` member's certificate is verified when it is probed, not here.)
/// Validate syntax without resolving DNS, so a temporarily unavailable name does not
/// prevent a standby member from starting.
pub fn validate_probe_url(url: &str) -> Result<(), String> {
    let invalid = || {
        format!("{url:?}: expected http(s)://host:port (or http(s)://[ipv6]:port), with no path or query")
    };
    if !url.starts_with("http://") && !url.starts_with("https://") {
        return Err(format!(
            "{url:?}: standby heartbeat probes support only http:// and https:// URLs"
        ));
    }
    // Characters on which URL parsers disagree about where the host ends (backslash), that name an
    // interface rather than a host (a zone id, `%`), or that never belong in an origin. The Python
    // clients refuse the same spellings (`server.split_member_url`).
    if url.contains('#')
        || url
            .chars()
            .any(|c| c <= ' ' || c == '\x7f' || c == '\\' || c == '%')
    {
        return Err(invalid());
    }
    let uri: Uri = url.parse().map_err(|_| invalid())?;
    let authority = uri.authority().ok_or_else(invalid)?;
    if authority.host().is_empty() || authority.as_str().contains('@') {
        return Err(invalid());
    }
    // Non-ASCII hosts and malformed absolute names are refused exactly as the Python clients do
    // (`sigil.server.tls_server_name`), whatever the scheme.
    let host = authority.host();
    let bare = host
        .strip_prefix('[')
        .and_then(|h| h.strip_suffix(']'))
        .unwrap_or(host);
    crate::client::tls_server_name(bare).map_err(|e| format!("{url:?}: {e}"))?;
    if authority.port_u16().filter(|p| *p != 0).is_none() {
        return Err(format!(
            "{url:?}: standby heartbeat probes require an explicit nonzero port"
        ));
    }
    if !matches!(uri.path_and_query().map(|p| p.as_str()), None | Some("/")) {
        return Err(invalid());
    }
    Ok(())
}

pub fn validate_probe_urls(urls: &[String]) -> Result<(), String> {
    for (index, url) in urls.iter().enumerate() {
        validate_probe_url(url).map_err(|e| format!("member URL {}: {e}", index + 1))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::validate_probe_url;

    #[test]
    fn accepts_root_http_origins() {
        for url in [
            "https://example.test:7000",
            "https://[::1]:7443/",
            "http://example.test:7000",
            "http://127.0.0.1:7000/",
            "http://[::1]:7000",
        ] {
            assert_eq!(validate_probe_url(url), Ok(()), "{url}");
        }
    }

    #[test]
    fn rejects_targets_the_heartbeat_client_cannot_use() {
        for url in [
            "HTTPS://example.test:7000",
            "ftp://example.test:7000",
            "https://user:pw@example.test:7000",
            "https://example.test",
            "https://example.test:7000/v0",
            "HTTP://example.test:7000",
            "example.test:7000",
            "http://example.test",
            "http://example.test:0",
            "http://example.test:65536",
            "http://example.test:7000/v0",
            "http://example.test:7000/?q=1",
            "http://user@example.test:7000",
            "http://:7000",
            "http://example.test:7000#fragment",
            "http://[fe80::1%25eth0]:7000",
            "http://example.test:7000\\@evil.test",
            "http://example.test :7000",
        ] {
            assert!(validate_probe_url(url).is_err(), "{url}");
        }
    }
}

"""TLS for the chaos test doubles (the Byzantine processes): the same listener behaviour as the daemons.

``serve_tls(server, cert, key)`` makes an ``http.server`` server speak HTTPS only (TLS 1.2 minimum). The
handshake runs in the handler thread, so a client that stalls it cannot block ``accept``; a failed handshake
(a client that does not trust the certificate, a plain-HTTP client) just ends that connection.
"""

import ssl


def serve_tls(server, cert: str, key: str):
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    ctx.minimum_version = ssl.TLSVersion.TLSv1_2
    ctx.load_cert_chain(cert, key)
    real = server.get_request

    def get_request():
        sock, addr = real()
        return ctx.wrap_socket(sock, server_side=True, do_handshake_on_connect=False), addr

    server.get_request = get_request
    handler = server.RequestHandlerClass
    real_handle = handler.handle

    def handle(self):
        if isinstance(self.connection, ssl.SSLSocket):
            try:
                self.connection.do_handshake()
            except (OSError, ssl.SSLError):
                return
        real_handle(self)

    handler.handle = handle
    return server

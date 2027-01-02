"""Record the STATUS replies consumed by a chaos wallet's own release sweep."""
from contextlib import contextmanager
from threading import local

from sigil.charter import MAX_WITNESSES
from sigil.server import RemoteNetwork
from sigil.witness import Rejected


class ReleaseTraceNetwork(RemoteNetwork):
    def __init__(self, *args, **kwargs):
        self._capture = local()
        super().__init__(*args, **kwargs)

    @contextmanager
    def capture_status(self, sigil, pledge):
        summary = {"replies": [], "omitted": 0}
        previous = getattr(self._capture, "active", None)
        self._capture.active = (sigil, pledge, summary)
        try:
            yield summary
        finally:
            self._capture.active = previous

    def _client(self, url):
        previous = self._clients.get(url)
        client = super()._client(url)
        if client is not None and client is not previous:
            self._trace(client, "member")
        return client

    def _standby_client(self, url):
        previous = self._standbys.get(url)
        client = super()._standby_client(url)
        if client is not None and client is not previous:
            self._trace(client, "standby")
        return client

    def _trace(self, client, role):
        status = client.status

        def traced(sigil, *at):   # ``at``: the optional generation of a STATUS with evidence
            active = getattr(self._capture, "active", None)
            if at or active is None or sigil != active[0] or active[1] is None:
                return status(sigil, *at)
            _, (gen, tid, _expires), summary = active
            # A charter supports up to 128 members and 128 standby members.
            # The directory may also list retired or duplicate addresses.
            if len(summary["replies"]) >= 2 * MAX_WITNESSES:
                summary["omitted"] += 1
                return status(sigil)
            # Identity and version are cached client INFO; STATUS does not attest them.
            row = {"role": role, "client_pk": client.pk, "client_version": client.version}
            summary["replies"].append(row)
            try:
                reply = status(sigil)
            except Rejected as exc:
                row["error"] = type(exc).__name__
                raise
            # The state the reply reports (SPEC §5.3): rule 3 counts only the version checked.
            row.update(reply_version=reply.get("version"),
                       handed_over=reply.get("fenced" if role == "standby" else "frozen"))
            if role == "standby":
                row.update(binding_count=len(reply["bindings"]),
                           matching_binding=[gen, tid] in reply["bindings"])
            else:
                row.update(record_gen=reply["gen"], has_binding=reply.get("tid") is not None,
                           matching_binding=(reply["gen"], reply.get("tid")) == (gen, tid),
                           vote_count=len(reply["votes"]), matching_vote=any(
                               (v["gen"], v["tid"]) == (gen, tid) for v in reply["votes"]))
            return reply

        client.status = traced

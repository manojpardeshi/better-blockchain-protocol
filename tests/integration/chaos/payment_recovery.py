"""Bounded evidence from seal calls made by the wallet during a settlement pass."""

from collections import deque
from contextlib import contextmanager
from unittest.mock import patch

from sigil import model
from sigil.wallet import SealFailed


class RecoverySealTrace:
    def __init__(self):
        self.recent = deque(maxlen=64)
        self.total = 0

    @contextmanager
    def observe_wallet(self, wallet, payments):
        """Observe only seal calls nested inside this wallet's normal recovery passes."""
        release = wallet.release_expired_pledges
        wallet_pass = 0

        def observed_release():
            nonlocal wallet_pass
            wallet_pass += 1
            return self._recover(wallet, release, payments, wallet_pass)

        with patch.object(wallet, "release_expired_pledges", observed_release):
            yield

    def _recover(self, wallet, release, payments, wallet_pass):
        seal = wallet.seal
        def observed_seal(header, *args, **kwargs):
            tid = model.transition_id(header)
            if tid not in payments:
                return seal(header, *args, **kwargs)
            event = {"wallet": wallet.name, "tid": tid, "wallet_recovery_pass": wallet_pass, "outcome": "unexpected-error"}
            try:
                seals = seal(header, *args, **kwargs)
            except SealFailed as exc:
                event.update(outcome="seal-failed", failed_sigil=exc.sigil, verified_votes=len(exc.votes),
                             reported_conflict_votes=len(exc.conflicts))
                raise
            except ValueError:
                event["outcome"] = "value-error"
                raise
            else:
                event["outcome"] = "returned"
                return seals
            finally:
                self.recent.append(event)
                self.total += 1

        with patch.object(wallet, "seal", observed_seal):
            return release()

    def report(self, wallet_name, tid):
        # An empty list says no matching call in the retained window. Older calls may be gone.
        return {"attempts": [event for event in self.recent
                             if event["wallet"] == wallet_name and event["tid"] == tid],
                "older_payment_attempts_omitted_across_wallets": self.total - len(self.recent)}

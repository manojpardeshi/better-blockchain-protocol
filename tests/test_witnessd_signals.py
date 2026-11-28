"""Signal delivery around the daemon's idle wait must not require a lock."""

import signal
import unittest
from unittest.mock import patch

from sigil.witnessd import _install_stop_handler, _wait_for_stop


class StopSignalTests(unittest.TestCase):
    def _handlers(self):
        handlers = {}
        with patch("sigil.witnessd.signal.signal", side_effect=handlers.__setitem__):
            stop = _install_stop_handler()
        self.assertEqual(set(handlers), {signal.SIGTERM, signal.SIGINT})
        return stop, handlers

    def test_signal_during_wait_wakes_daemon(self):
        for sig in (signal.SIGTERM, signal.SIGINT):
            with self.subTest(sig=sig):
                stop, handlers = self._handlers()

                def deliver(_delay):
                    handlers[sig](sig, None)

                with patch("sigil.witnessd.time.sleep", side_effect=deliver) as sleep:
                    _wait_for_stop(stop)
                self.assertTrue(stop.requested)
                sleep.assert_called_once_with(0.1)

    def test_signal_before_wait_is_not_lost(self):
        stop, handlers = self._handlers()
        handlers[signal.SIGTERM](signal.SIGTERM, None)
        with patch("sigil.witnessd.time.sleep") as sleep:
            _wait_for_stop(stop)
        sleep.assert_not_called()


if __name__ == "__main__":
    unittest.main()

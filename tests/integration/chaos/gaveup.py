"""When the settle phase runs out of its own time: say so, instead of reporting it as a product anomaly.

Every liveness class of the settle phase (``pledge-unsettled``, ``payment-undelivered``, ``final-payment-failed``,
``STAMPS-paid-order-lost`` and the desk-income entry that goes with it, ``bond-unclaimed``) is "the harness looked
when its time was up and the thing was not done". On a busy machine that is not evidence about the product: a
wallet's client timeout is 1.5 s (the faults' value), a pass over the wallets can take the whole budget, and a
pass that never ran settles nothing.

So each settle step gets a second, patient window after its normal one (``ChaosRun.extra_time``: longer client
timeouts, ``Config.settle_extra`` seconds times the load factor, a minimum number of passes):

* still wrong after it: the original class, unchanged, a failure;
* done in it: ``harness:settle-gave-up``, one entry per item with the class it would have been (``would_be``), how
  long the extra window took and the machine's load. It is counted and printed. It is excused from the run's exit
  status only if the machine was busy (``overloaded``): on an idle machine a product that needs the second window
  is as much a finding as before, and the entry fails the run.

Nothing here touches the safety invariants, and nothing is retried after the second window.
"""

import os

GAVE_UP = "harness:settle-gave-up"
OVERLOADED_AT = 1.5        # load average per CPU from which a late settle is put down to the machine
MAX_LOAD_FACTOR = 4.0      # the most the load can stretch a budget
PATIENT_TIMEOUT = 10.0     # client timeout of the second window (the product default is 5 s; the faults use 1.5 s)
MIN_EXTRA_PASSES = 10      # passes the second window makes at least, however long one takes


def machine_load() -> dict:
    """The load now: the higher of the 1- and 5-minute averages decides (a burst that just ended still counts)."""
    avg = os.getloadavg()
    cpus = os.cpu_count() or 1
    per_cpu = max(avg[0], avg[1]) / cpus
    return {"loadavg": [round(x, 1) for x in avg], "cpus": cpus, "overloaded": per_cpu >= OVERLOADED_AT}


def load_factor(load: dict | None = None) -> float:
    load = load or machine_load()
    return min(MAX_LOAD_FACTOR, max(1.0, max(load["loadavg"][0], load["loadavg"][1]) / load["cpus"]))


def fails(entry: dict) -> bool:
    """Does this liveness entry fail the run?"""
    if entry["kind"].startswith("known:"):
        return False
    return not (entry["kind"] == GAVE_UP and entry.get("overloaded") is True)

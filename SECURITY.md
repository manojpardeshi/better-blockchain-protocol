# Security policy

## Status

Sigil is an **unaudited research prototype**. It has not had an independent security
review, it is not intended to protect real funds, and nothing in this repository is a
guarantee of safety. See `docs/AI_THREAT_MODEL.md` and `docs/VERIFICATION.md` for what is
and is not checked.

## Reporting a vulnerability

Please report suspected vulnerabilities **privately** using GitHub security advisories:
open the repository's **Security** tab and choose **Report a vulnerability**. Do not file
public issues or pull requests for security problems.

Helpful details: the affected component (Python reference, Rust witness, wire format,
formal model), a minimal reproduction or failing test, and the impact you expect
(double spend, counterfeit, theft, liveness loss, denial of service, privacy leak).

We aim to acknowledge reports promptly and to publish a fix and an advisory once a
fix is available. As a research project we cannot offer a bounty or a fixed response
time.

## Scope

In scope: the code, wire format and formal models in this repository. Out of scope:
deployments run by third parties and weaknesses that only follow from violating the
documented assumptions (for example more than `f` Byzantine witnesses in a constellation).

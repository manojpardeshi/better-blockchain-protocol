"""Source-checkout entry point for the packaged offline payment verifier."""

from sigil.verify_payment import main, verify_payment

__all__ = ["main", "verify_payment"]


if __name__ == "__main__":
    raise SystemExit(main())

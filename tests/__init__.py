import os

# A developer running the suite from a terminal must never be prompted for a wallet passphrase.
os.environ.setdefault("SIGIL_WALLET_NO_PROMPT", "1")

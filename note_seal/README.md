# note_seal

The client data a settlement publishes for each output note, version 0x01, written down to the
byte: a view tag, an X-Wing (ML-KEM-768 + X25519) ciphertext and a ChaCha20-Poly1305 seal of the
opening of the note. The pool counts these bytes and never reads them. `src/lib.rs` gives the
layout; `src/bin` seals, opens and derives a payee address.

Superseded: the shielded pool does not write this format. Its wallets seal notes with the
`payment` module of NON-OS/shielded-pool `core` (`core/src/payment/seal.rs`), whose bytes differ, so a note sealed here does not
open there, nor the other way. This crate is kept as the written record of version 0x01.

    cargo test --release -p note_seal

# nonos-stark

The format 7 engine: Goldilocks with F_p^2 challenges, FRI at radix 8, a 2^23 domain at rate 2^-6,
shared between the kernel and the bootloader. Its system map and its statement of what it proves
are [src/README.md](src/README.md); its soundness, 76.66 to 78.29 summed bits with the chained query
grind credited at its last piece, is [docs/12](../docs/12-soundness.md).

Format 7 receives no transcript change. Its consumers move to format 8 (`stark8`); the README at
the repository root lists each and where it stands.

## Build and test

    cargo test --release -p nonos-stark --features parallel

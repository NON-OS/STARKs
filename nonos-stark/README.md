# nonos-stark

> **Format 7, being retired; superseded by [`stark8`](../stark8/README.md) and [`air8`](../air8/README.md); kept unchanged until its last consumer moves** ([the consumer table](../README.md#format-7-and-its-consumers)).

The format 7 engine: Goldilocks with F_p^2 challenges, FRI at radix 8, a 2^23 domain at rate 2^-6,
shared between the kernel and the bootloader. Its system map and its statement of what it proves
are [src/README.md](src/README.md); its soundness, 76.66 to 78.29 summed bits with the chained query
grind credited at its last piece, is [stark_proofs/docs/12](../stark_proofs/docs/12-soundness.md).

## Build and test

    cargo test --release -p nonos-stark --features parallel

# A Unique Ground State Makes the 1D Quantum Spectral Gap Computable

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25464408](https://doi.org/10.5281/zenodo.25464408)).

The paper is about infinite quantum spin chains that are translation invariant and have interactions of finite range. If such a chain has exactly one ground state, its spectral gap can be computed to any accuracy from rational approximations of the interaction. For these chains the paper gives finite certificates for lower bounds, proves that the gaps of rings converge to the gap of the infinite chain with a computable ring size for each accuracy, and applies this to the spin-one Heisenberg antiferromagnet.

What is in this repository:

- `lean/`: the definitions, the theorems of the paper and their proofs, in Lean 4 with Mathlib.
- `LICENSE`, `NOTICE`: the terms of use.

The Lean proofs take four theorems of other authors as hypotheses. The README of the `lean` folder lists them.

Start with the [README of the `lean` folder](lean/README.md).

Written with the help of AI.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.

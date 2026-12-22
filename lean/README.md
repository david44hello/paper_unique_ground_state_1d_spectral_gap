# Lean 4 Formalization — Unique Ground State and 1D Spectral Gap Computability

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap).

This Lean 4 library formalizes the main theorems and applications of *A Unique Ground State Makes the 1D Quantum Spectral Gap Computable* (Sections 1–8), including the equivalence of unique gapped ground states with periodic ring gaps and finite certificates, uniform gap computability and effective twist-uniform size thresholds on rational entry names, the direct Section 3 overlap bound from Ukai Theorem 3.1 together with reconnection from the Matsui split representation, effective spectral-flow stability, and the concrete spin-one Heisenberg antiferromagnet application, proved from explicit hypotheses: cited results, standard theorems, and several steps that are argued in the paper and not formalized here. All of them are listed in [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

With Lean 4 (`v4.35.0`) installed, run from the `lean/` directory:

```bash
bash scripts/check.sh
```

On success it prints:

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.

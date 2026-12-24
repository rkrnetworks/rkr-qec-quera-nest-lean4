# RKR Networks — Formal Lean 4 Distance Upper-Bound Proofs (QuEra & NeST)

This repository contains three standalone, zero-dependency Lean 4 (`v4.33.1`) kernel-checked proofs of code-capacity distance upper bounds for three public quantum error-correcting codes. Each file builds the check matrices of the published code directly and checks an explicit nontrivial logical operator of the stated weight.

## 1. QuEra / Harvard / MIT, Nature Physics 2024: lifted product code `B^30_20` `[[1020, 136, <=20]]`

File: `QuEra_NatPhys24_LP1020_d16.lean`

Source: Xu et al., *Constant-Overhead Fault-Tolerant Quantum Computation with Reconfigurable Atom Arrays*, Nature Physics 2024 (`arXiv:2308.08648`, Eqs. 5-6).

Result: `d_X <= 16` and `d_Z <= 16`, tightening the published bound `d <= 20` by 4.

Effect: the number of code-capacity errors the code is guaranteed to correct drops from 9 to 7, since `floor((16 - 1) / 2) = 7`.

```bash
lean QuEra_NatPhys24_LP1020_d16.lean
```

## 2. QuEra / Harvard / MIT, Phys. Rev. X: Magic Tricycle `[[480, 15, (d_X <= 48, d_Z <= 14)]]`

File: `QuEra_PRX_MagicTricycle480_dX40.lean`

Source: Menon et al., *Magic tricycles*, Phys. Rev. X (`arXiv:2508.10714`, Eq. 1, Tables 1 and 2).

Result: `d_X <= 40`, tightening the published bound `d_X <= 48` by 8.

Effect: the number of code-capacity X errors the code is guaranteed to correct drops from 23 to 19, since `floor((40 - 1) / 2) = 19`.

```bash
lean QuEra_PRX_MagicTricycle480_dX40.lean
```

## 3. NeST: `structured_mitten` `[[840, 168, 18]]`

File: `NeST_StructuredMitten840_dX17.lean`

Source: Adam Siegel, NeST (`arXiv:2610.28538`), code `processor_codes/structured_mitten/[[840,168,18]]` in `github.com/a7b/yarn`.

Result: `d_X <= 17`, so `d <= 17`. This refutes the stated equality `d = 18`.

Effect: the guaranteed number of correctable errors is unchanged. A code of distance 18 guarantees `floor((18 - 1) / 2) = 8` corrections, and `floor((17 - 1) / 2) = 8` as well, so the guaranteed error correction remains 8.

```bash
lean NeST_StructuredMitten840_dX17.lean
```

## Verification

Each file needs only bare Lean 4 (`leanprover/lean4:v4.33.1`), pinned in `lean-toolchain`. There is no Mathlib and no other external package. An exit code of 0 with no output means the Lean kernel checked every theorem in the file.

## Attribution

Ajay Kumar Ravipati, RKR NETWORKS LLP. Released under the MIT License.

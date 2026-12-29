# Saloff-Coste's (2004) Heat Kernel Question Answered: Long-Time Decay Is Not a Quasi-Isometry Invariant

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/DXMWV.GVJQD  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25755727  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25755726

## Abstract

Saloff-Coste asked in 2004 whether, among complete Riemannian manifolds of bounded geometry, the long-time decay of the heat kernel on the diagonal is invariant under quasi-isometry, either at a fixed point or for the supremum over all points. For regular covers of closed manifolds this is a theorem of Pittet and Saloff-Coste. We show that both answers are negative in general. For any two exponents a and b larger than 3/2 we construct a surface with two complete metrics of bounded geometry, each bounded by a constant times the other, whose heat kernels at every point of the diagonal decay like t^(-a+o(1)) and like t^(-b+o(1)). We also construct two such metrics for which the suprema of the heat kernels are not equivalent, even after a constant change of time. The second construction develops an idea of Hermon on mixing times of finite graphs. On graphs, the decay at a fixed vertex can change already between two weights on the edges of one tree that take only the values 1 and 1 + ε, with ε > 0 as small as we like.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_heat_kernel_decay_quasi_isometry/tree/main/lean

This repository includes a partial Lean 4 (`v4.37.1`) formalization in `lean/` covering `18` compared declarations checked with Lean 4, `lake comparator` against `RegistryChallenge.lean`, and `nanoda` (`0.4.32`), with no custom axioms. `9` declarations are proved unconditionally (the entire Section 4 finite-graph island construction, `Proposition 4.1` and `Lemmas 4.2–4.5`; the Section 7 bounded-degree weighted tree construction and SRW spectral comparison, `Proposition 7.1` and `srw_spectral_comparison`; the Section 1 non-equivalence corollary; and the 1D radial Poincaré core of `Lemma 2.1`). Neither of the two main curved-surface theorems (`Theorem 1.1` and `Theorem 1.2`) is proved without own-paper hypotheses: those `2` theorems and the other `6` curved-surface results (`Propositions 2.6` and `5.1`, `Lemmas 2.2–2.5`) are proved only conditionally under explicit typed Riemannian-gluing, Brownian-motion/heat-kernel, and Sarnak–Xue spectral-gap interface hypotheses that include unformalized steps of this paper's own proof (not proved in this repository), and `Lemma 7.2` assumes explicit nonincreasing-return-probability hypotheses. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, omissions, and verification instructions.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_heat_kernel_decay_quasi_isometry/

## Contents

- `paper/heat_kernel_decay_quasi_isometry_v1.pdf`: the paper (v1, 16 pages).
- `paper/heat_kernel_decay_quasi_isometry_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_heat_kernel_decay_quasi_isometry/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_heat_kernel_decay_quasi_isometry/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 13:36:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982177** (`2026-12-29 13:44:29 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_heat_kernel_decay_quasi_isometry/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_heat_kernel_decay_quasi_isometry/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (27 files: Lean 4 formalization) | RFC 3161 (DigiCert): `2026-12-29 20:09:58 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 20:10 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

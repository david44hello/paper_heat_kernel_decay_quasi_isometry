# What to Read: Lean 4 Formalization Guide

Theorem, proposition, and lemma numbers follow version 1 of *Saloff-Coste's (2004) Heat Kernel Question Answered: Long-Time Decay Is Not a Quasi-Isometry Invariant*.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## File Map

- `HeatKernelQI/Defs.lean` — Single library file holding all mathematical definitions referenced by the compared statements: finite matrix exponential `matExp`, finite connected multigraphs `FiniteMultiGraph`, continuous-time heat kernel `graphHeatKernel`, killed-at-one-vertex kernel `killedHeatKernel`, the explicit Section 4.1 island-chain construction (`IslandState`, `islandMass`, `islandGenerator`, `islandKernel`, `islandSurvProb`), infinite bounded-degree weighted graph Laplacian `graphL2Generator` and heat kernel `graphL2HeatKernel` on `ℓ²(V)`, the sparse piece schedule `pieceKind`, Fekete rate `homDecayRate`, Saloff-Coste equivalences `HeatKernelEquiv` / `HeatKernelEquivLarge`, and the curved-surface interface structures (`HittingSymmetryData`, `PointwiseHittingSystem`, `PointwiseDecaySystem`, `PointwiseSurfaceFamily`, `SurfaceLimitData`, `SupSurfaceFamily`).
- `HeatKernelQI/FiniteMarkov.lean` — Unconditional `matExp` continuous-time Markov semigroup toolkit (semigroup law, differentiation, transpose, uniformization nonnegativity, row sums, detailed balance, Duhamel perturbation formula, monotone comparison, diagonal antitonicity, superharmonic spectral-gap decay, FTC superharmonic exit-probability bound) and proof of **Lemma 4.5** (`lem_kill`).
- `HeatKernelQI/IslandMass.lean` — Unconditional proof of **Lemma 4.2** (`lem_mass`).
- `HeatKernelQI/IslandFast.lean` — Unconditional proof of **Lemma 4.3** (`lem_fast`) via superharmonic spectral decay and a single Duhamel cut on `fastRegion` using the `(30/1000, 17/1000)` exit barrier.
- `HeatKernelQI/IslandSlow.lean` — Unconditional proof of **Lemma 4.4** (`lem_slow`) via a global space-time superharmonic barrier combining `(3/100, 1/20)` `tilt`, `2^{-k}` `cushion`, and an exponential timer.
- `HeatKernelQI/PropGraphs.lean` — Unconditional proof of **Proposition 4.1** (`prop_graphs`) constructing the blowup multigraphs `Γ_n`, proving the exact lumping identity `eq:lump`, and deriving parts (a), (b), and (c).
- `HeatKernelQI/TreeCore.lean` — Unconditional proof of **Proposition 7.1** (`prop_tree`) via an alternate degree-`≤ 5` tree construction (a ray `line n`, a binary escape tree `branch n w` attached at each vertex `n` whose edge weights switch between `1` and `1 + ε`, and sparse finite arms `arm n j` of length `L_i²` at scales `L_{i+1} = L_i^4`), proving `G.IsTree`, weights in `{1, 1 + ε}`, shifted-series uniformization bounds, a cubic-profile subsolution + Cauchy–Schwarz lower bound for weight `1`, and a quadratic-profile barrier supersolution upper bound for weight `1 + ε`.
- `HeatKernelQI/TimeChange.lean` — Proofs of **Lemma 7.2** (`lem_tc`, given explicit nonincreasing-return-probability hypotheses `hZ_anti`, `hZc_anti`), the unconditional **Section 7 SRW spectral comparison** (`srw_spectral_comparison`), and the unconditional **1D radial funnel/trap Poincaré core of Lemma 2.1** (`lem_poin_radial`).
- `HeatKernelQI/PointwiseHitting.lean` — Proofs of **Lemmas 2.2–2.5** (`lem_sym`, `lem_block`, `lem_rate`, `lem_small`), including Fekete's lemma and exact combinatorial counting on the sparse square schedule `S = {i² : i ≥ 2}`.
- `HeatKernelQI/PointwiseDecay.lean` — Conditional proofs (given `PointwiseDecaySystem` / `PointwiseSurfaceFamily`) of **Proposition 2.6** (`prop_decay`, asymptotic evaluation of the assumed `q_lower_step` and `q_upper_split` bounds plus Harnack reduction) and **Theorem 1.1** (`thm_point`, parameter selection for arbitrary `a, b > 3/2`).
- `HeatKernelQI/SupSurface.lean` — Proofs of the limit-and-convexity half of **Proposition 5.1 Step 4** (`prop_limit`, convexity on the simplex and uniform convergence on `[σ₀, σ₁]`), **Theorem 1.2** (`thm_sup`, consuming unconditional `prop_graphs` and `lem_kill`), and the **Section 1 non-equivalence corollary** (`not_heatKernelEquivLarge_of_sup_ratio`).
- `HeatKernelQI/Witnesses.lean` — Four top-level concrete compiled non-vacuous witnesses (with concrete `PointwiseHittingSystem` and `PointwiseDecaySystem` instances) proving that all six curved-surface interface structures are jointly satisfiable on concrete non-trivial objects.
- `HeatKernelQI/Paper/Statements.lean` — All 18 compared paper-facing declarations.
- `HeatKernelQI.lean` — Root library aggregator.
- `RegistryChallenge.lean` — Statement-only mirror of `HeatKernelQI/Defs.lean` + `HeatKernelQI/Paper/Statements.lean` with `:= by sorry` proof bodies.
- `RegistrySolution.lean` — Solution wrapper importing `HeatKernelQI.Paper.Statements`.
- `comparator.json` — Comparator configuration listing all 18 compared declarations and Lean's three standard axioms.
- `PrintAxioms.lean` — Runs `#print axioms` on all 18 compared declarations and 4 witnesses.
- `scripts/check.sh` — Source-policy scan (excluding only `RegistryChallenge.lean` from the `sorry` scan; forbidding custom `axiom` declarations everywhere), full build, and `PrintAxioms.lean` verification.
- `FROZEN_STATEMENTS_SHA256SUMS` — SHA-256 hashes of the frozen statement, definition, and comparator configuration files.

## Comparing the Statements

- **Unconditional discrete & 1D analytic results (9 declarations):** `prop_graphs`, `lem_mass`, `lem_fast`, `lem_slow`, `lem_kill`, `prop_tree`, `srw_spectral_comparison`, `not_heatKernelEquivLarge_of_sup_ratio`, and `lem_poin_radial` carry zero external hypotheses and zero custom axioms.
  - Note on `lem_slow`: `P_{o_n}(T_ω > t)` is expressed directly via the killed semigroup survival sum `islandSurvProb n hn true t = ∑_{c ∈ I} (exp(t L̂^I))_{o_n, c}`, which equals the continuous-time survival probability prior to hitting `ω`.
  - Note on `prop_tree`: the continuous-time heat kernel on the infinite degree-`≤ 5` tree is `graphL2HeatKernel` = `(exp(s L_w) δ_v)(u)` where `L_w` is the bounded self-adjoint graph Laplacian on `ℓ²(V)`.
  - Note on `lem_poin_radial`: covers the exact 1D funnel `[3, R]` and trap `[0, ℓ]` Poincaré inequalities; 2D compact-piece assembly is not formalized.
- **Time-change comparison (1 declaration):** `lem_tc` proves the return-probability comparison under a bi-Lipschitz time change `c (b - a) ≤ B(b) - B(a) ≤ C (b - a)` (equivalent to increasing absolutely continuous `B` with `c ≤ B' ≤ C` a.e.), taking joint measurability and nonincreasing return probabilities (`hZ_anti`, `hZc_anti`) as explicit hypotheses rather than deriving antitonicity from symmetrizability inside `lem_tc`.
- **Curved-surface results (8 declarations; 0 of 2 main curved-surface theorems closed without own-paper 2D/PDE steps):** `thm_point`, `thm_sup`, `prop_decay`, `lem_sym`, `lem_block`, `lem_rate`, `lem_small`, and `prop_limit` carry explicit typed interface structures (`PointwiseSurfaceFamily`, `PointwiseDecaySystem`, `PointwiseHittingSystem`, `HittingSymmetryData`, `SurfaceLimitData`, `SupSurfaceFamily`) representing the unformalized 2D Riemannian gluing, Brownian motion / heat kernel / Harnack / global Green–hitting comparability (`HittingSymmetryData`) / forward and backward `Ublock`-sandwich inequalities and Lemma 2.2 symmetry `F_sym_lo`/`F_sym_hi` (`PointwiseHittingSystem`) / `A₂`'s `ℓ`-independence `hom2_eq` and `recurrence_hit` (`PointwiseSurfaceFamily`) / Chen–Fukushima trace Dirichlet form steps (`PointwiseDecaySystem`), Steps 1–3 of Proposition 5.1 (including Sarnak–Xue / Kelmer–Silberman hyperbolic congruence covers, full-sequence convergence to a single fixed eigenbasis `b` with repeated-eigenspace subsequence extraction applied outside Lean) plus the Step 4 spectral expansion, uniform exponential remainder bound, and finite-graph spectral representation `q_spectral` (`SurfaceLimitData`), and Riemannian ball-isometry localization plus Proposition 5.1's limit bounds (`SupSurfaceFamily`, assumed directly without invoking `prop_limit`). These include steps of this paper's own 2D geometric and PDE proofs, as openly disclosed in `README.md` and `CLAIM_MAP.tsv`. Zero custom Lean axioms are used anywhere.

## How This Release Was Checked

- **Lean 4 (`v4.37.1`, Mathlib `v4.37.1`):** Clean build of `HeatKernelQI`, `RegistryChallenge`, and `RegistrySolution`, plus `PrintAxioms.lean` confirming only Lean's three standard axioms.
- **Comparator (`lake --no-cache comparator --config=comparator.json`):** Independently checks that the 18 proved declarations in `RegistrySolution` match the elaborated types in `RegistryChallenge` and use only Lean's three standard axioms. Comparator checks agreement between the proved Lean theorems and the stated Lean declarations; alignment with the manuscript is checked separately by reading against version 1 of the paper.
- **Independent proof checker (`nanoda`):** Independently replays the exported proof terms alongside Comparator.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).

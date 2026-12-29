<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Nine compared results — the entire finite-graph island construction of Section 4 (Proposition 4.1 and Lemmas 4.2–4.5), the infinite bounded-degree weighted tree construction and SRW spectral comparison of Section 7 (Proposition 7.1 and `srw_spectral_comparison`), the Section 1 non-equivalence corollary, and the 1D radial funnel/trap Poincaré core of Lemma 2.1 — are proved unconditionally from Lean's three standard axioms. Zero of the two main curved-surface theorems (Theorems 1.1 and 1.2) are closed without own-paper 2D geometric and PDE steps: the eight curved-surface results (Theorems 1.1 and 1.2, Propositions 2.6 and 5.1, and Lemmas 2.2–2.5) are proved given explicit typed Riemannian-gluing, Brownian-motion/heat-kernel, and Sarnak–Xue spectral-gap interface hypotheses that include steps of this paper's own proof (listed below), and Lemma 7.2 (`lem_tc`) is proved given explicit nonincreasing-return-probability hypotheses `hZ_anti`, `hZc_anti` (zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs obey every rule of Lean's kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the 18 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_heat_kernel_decay_quasi_isometry/
<!-- LIVE-LINKS-END -->

# Saloff-Coste's (2004) Heat Kernel Question Answered: Long-Time Decay Is Not a Quasi-Isometry Invariant (Lean 4 Formalization)

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_heat_kernel_decay_quasi_isometry).

## Scope, What Is Proved, and What Remains Assumed

This folder contains the Lean 4 formalization of **Theorems 1.1 and 1.2**, **Propositions 2.6, 4.1, 5.1, and 7.1**, and **Lemmas 2.1 (1D core), 2.2–2.5, 4.2–4.5, and 7.2** (18 compared declarations in `HeatKernelQI/Paper/Statements.lean`, mirrored verbatim in `RegistryChallenge.lean`, plus 4 concrete compiled non-vacuous witnesses in `HeatKernelQI/Witnesses.lean`). All Lean proofs compile without `sorry` and with zero custom Lean axioms, using only Lean's three standard axioms.

**Main-theorem status (read first):** `0` of `2` main curved-surface theorems (**Theorems 1.1 and 1.2**) are closed without own-paper 2D geometric and PDE steps — both depend on explicit typed surface-analysis interface structures (`PointwiseSurfaceFamily`, `SupSurfaceFamily`) detailed below. By contrast, the entire Section 4 finite-graph construction (**Proposition 4.1** and **Lemmas 4.2–4.5**) and the Section 7 infinite weighted tree (**Proposition 7.1**) are proved **100% unconditionally** from Lean's three standard axioms.

### Unconditional Discrete & 1D Analytic Results (9 Declarations, Zero External Hypotheses)

Nine of the 18 compared declarations are proved **unconditionally** on concrete Mathlib objects with zero external hypotheses and zero custom axioms, and a tenth (**Lemma 7.2 `lem_tc`**) is proved given explicit nonincreasing-return-probability hypotheses (`hZ_anti`, `hZc_anti`):

1. **Proposition 4.1 (`prop_graphs`):** Constructs the explicit finite connected multigraphs `Γ_n` (blown up from the island chain of Section 4.1) with `N_n → ∞` vertices, two edge weights `w^(1), w^(2) ∈ {1, 2}`, continuous-time transition kernels `q_s = exp(s L)`, and times `s_n > 0` satisfying parts (a), (b), and (c). (This paper does not re-prove Hermon's bounded-degree mixing-time theorem; it proves the explicit finite-graph construction of Section 4.)
2. **Lemma 4.2 (`lem_mass`):** Proves `N / μ(o_i) ≤ exp(C₁ k_i)` uniformly for all `n ≥ 2` and `1 ≤ i ≤ n`.
3. **Lemma 4.3 (`lem_fast`):** Proves `p̂_t^(1)(z, z) ≤ C₂ / N` for all `n ≥ 2`, all states `z`, and all `t ≥ C₂ t_*`.
4. **Lemma 4.4 (`lem_slow`):** Proves `P_{o_n}^(2)(T_ω > (n - 1) t_* / 10) → 1` as `n → ∞`.
5. **Lemma 4.5 (`lem_kill`):** Proves that for any finite weighted multigraph `(Γ, w)`, vertex `u`, and `s > 0`, killing at rate `1` at `v_*` satisfies `q^† ≤ q` and there exists `v_*` with `q^†_s(u, u) ≥ (1 - s / N) q_s(u, u)`.
6. **Proposition 7.1 (`prop_tree`):** For every `ε > 0`, constructs a countable tree `G` of degree at most `5`, two symmetric edge weights `a, b ∈ {1, 1 + ε}`, vertex `o`, constants `ϱ > 1` and `c > 0`, and `L_i → ∞` with `p^a_s(o, o) ≥ c L_i^{-6} ϱ^{L_i} p^b_t(o, o)` for all `1 ≤ s ≤ L_i^4` and `t ≥ L_i^3`, where `p^w` is the continuous-time `ℓ²(G)` heat kernel `exp(s L_w)`. (The Lean proof uses an alternate degree-`≤ 5` tree construction with a ray, binary escape branches whose edge weights switch between `1` and `1 + ε`, and sparse finite arms of length `L_i²`, proving the exact same statement of Proposition 7.1 via uniformization, cubic/quadratic arm barrier profiles, and Cauchy–Schwarz.)
7. **Lemma 7.2 (`lem_tc`):** Proves the return-probability comparison `P(Z_s = u) ≤ (2 C / c) P(Ž_{c s / 2} = u)` under a random increasing bi-Lipschitz time change `Z_s = Ž_{B(s)}` with `B(0) = 0` and `c (b - a) ≤ B(b) - B(a) ≤ C (b - a)` (equivalent to increasing absolutely continuous `B` with `c ≤ B' ≤ C` a.e.), taking joint measurability and nonincreasing return probabilities (`hZ_anti`, `hZc_anti`) as explicit hypotheses (rather than constructing symmetrizable Markov chains and deriving diagonal antitonicity inside `lem_tc`; diagonal antitonicity for finite-graph Markov chains is proved separately in `FiniteMarkov.lean`).
8. **Section 7 SRW Spectral Comparison (`srw_spectral_comparison`):** Proves the pointwise spectral bounds `ξ^{2n} ≤ exp(-2n(1 - |ξ|))` and `exp(-4n(1 - ξ)) ≤ ξ^{2n} + exp(-2n)` for all `|ξ| ≤ 1` and `n : ℕ`.
9. **Section 1 Non-Equivalence Corollary (`not_heatKernelEquivLarge_of_sup_ratio`):** Proves that the Theorem 1.2 ratio `∀ i ≥ 1, ∃ t ≥ i, i Φ₁(t / i) ≤ Φ₂(t)` together with antitonicity and positivity of `Φ₁` rules out both `Φ₁ ≈ Φ₂` and the weaker large-time equivalence of Saloff-Coste Definition 1.2.
10. **Lemma 2.1, 1D Analytic Core (`lem_poin_radial`):** For `C¹` functions `u` (`HasDerivAt`, `ContinuousOn u'`), proves the exact Hardy–Poincaré inequality on the hyperbolic funnel end `[3, R]` (`R ≥ 3`, `u(R) = 0`) with area weight `e^s` (both `L²` norm and boundary trace bounded by `4` times the Dirichlet energy) and the exact Poincaré inequality on a trap cylinder `[0, ℓ]` (`ℓ ≥ 1`).

### Explicit Curved-Surface Interface Hypotheses & Unformalized Steps (Read First)

Because smooth 2D Riemannian manifold gluing along `S¹` collars, Brownian motion and minimal heat kernels on complete bounded-geometry Riemannian surfaces, elliptic/parabolic Harnack inequalities, Green's functions, Dirichlet-form trace processes (Chen–Fukushima Section 5.2), and Sarnak–Xue / Kelmer–Silberman congruence-cover spectral gaps are not formalized here, **steps of this paper's own 2D geometric and PDE constructions for Theorems 1.1 and 1.2 sit outside Lean and appear as explicit typed structure hypotheses**, listed item by item below:

1. **Lemma 2.1 (`lem_poin_radial`):** Lean proves only the 1D radial funnel and trap cylinder inequalities. The 2D compact-piece trace inequalities on `P^(i)`, `Q`, `D` and summation over the glued surface `M_θ` (and transience of `M_θ`) are not formalized in 2D.
2. **Lemma 2.2 (`lem_sym`):** Lean proves `C⁻¹ F(1, k) ≤ F(k, 1) ≤ C F(1, k)` given `HittingSymmetryData`, which assumes Green-function symmetry (`G_1k = G_k1`) and the global Green–hitting comparability bounds `C_G⁻¹ F(1, k) ≤ G_1k(k) ≤ C_G F(1, k)` and `C_G⁻¹ F(k, 1) ≤ G_k1(k) ≤ C_G F(k, 1)` from Lemma 2.2's strong-Markov separation step. Deriving those global Green–hitting bounds from Lemma 2.1, strong Markov, and elliptic Harnack sits in the surface interface.
3. **Lemma 2.3 (`lem_block`) and Lemma 2.4 (`lem_rate`):** Lean proves the Fekete decay rates `A_1, A_2 > 0`, the pure-block exponential hitting bounds, and (for `0 ≤ θ ≤ 1`) the `exp(-A k + O(√k))` rate on the exact sparse square schedule `pieceKind θ k` (`S = {i² : i ≥ 2}`), given `PointwiseHittingSystem θ` (strong Markov multiplicativity `eq:mult`, Harnack `F ≤ H f`, one-step bounds `eq:eta`, the forward and backward `Ublock`-sandwich inequalities `η H⁻¹ Ublock ≤ fCirc` and `F ≤ Ublock / η` on both `M_θ` and the homogeneous chains `M^(i)` proved in Lemmas 2.3 and 2.4, and Lemma 2.2 hitting symmetry `F_sym_lo`/`F_sym_hi` assumed directly inside `PointwiseHittingSystem` rather than derived via `lem_sym`). Constructing the Brownian hitting probabilities on `M_θ` and proving those inequalities sit in the surface interface.
4. **Lemma 2.5 (`lem_small`):** Lean proves `A₂ > 0` and `A₁(ℓ) → 0` as `ℓ → ∞` from `PointwiseSurfaceFamily`, which assumes `A₂`'s independence of `ℓ` (`hom2_eq`) and the recurrence hitting consequence (`∀ N ≥ 1, ε ∈ (0, 1), ∃ L₀ > 0, ∀ ℓ ≥ L₀, f₁(N) ≥ 1 - ε`). Constructing the zero-energy cutoff sequence `u_n` on the 2D infinite cylinder chain `M^∞` and proving `ℓ`-independence of `M^(2)` sit in the surface interface.
5. **Proposition 2.6 (`prop_decay`) and Theorem 1.1 (`thm_point`):** Lean proves the log-asymptotic rate evaluation from the assumed Section 3.1 lower-bound inequality (`q_lower_step`, using `k = log t / (2 log Λ) + O(√(log t))`) and the assumed Section 3.2 Case 1 / Case 2 upper-bound inequality (`q_upper_split`, using `L = √t / log t` and `n = ⌈(log t)²⌉₊ + 1`), the Harnack reduction from `p(t, x, x)` to `q(t)`, and the parameter selection (`Λ = exp(A₂ / (max a b - 3/2))`, `ℓ`, `θ₁, θ₂`) yielding exponents `-a` and `-b` for `Fam.diagHeatKernel M g₁`, `Fam.diagHeatKernel M g₂` on the nonempty point space `Fam.surfacePoint M` for any `a, b > 3/2`. These assume `PointwiseDecaySystem` / `PointwiseSurfaceFamily` (smooth glued bounded-geometry surfaces `M_{θ, ℓ, Λ}`, comparable metrics, parabolic Harnack, the Section 3.1 lower-bound inequality `q_lower_step`, and the Section 3.2 Case 1 / Case 2 upper-bound inequality `q_upper_split` derived from Chen–Fukushima trace Dirichlet forms and trap excursion tails `eq:exc`, plus `PointwiseHittingSystem`, `hom1_eq`, `hom2_eq`, and `recurrence_hit`).
6. **Proposition 5.1 (`prop_limit`):** Lean proves the limit-and-convexity half of Step 4 of Proposition 5.1 (convexity of the quadratic form on the simplex, deep-point convergence, and uniform convergence `a_m sup_x p_{X_m}(a_m σ / κ, x, x) → max_u q^†_σ(u, u)` on `[σ₀, σ₁]`) directly against our concrete `killedHeatKernel`. This assumes `SurfaceLimitData`, which encapsulates Steps 1–3 of Section 5.1 (the Sarnak–Xue / Kelmer–Silberman hyperbolic surfaces `Σ_m` with `a_m → ∞`, `inj(Σ_m) → ∞`, `λ₁(Σ_m) ≥ c_* > 0`, gluing of `X_m`, min-max construction of the `N` small eigenvalues, and full-sequence eigenfunction convergence to a single fixed eigenbasis `b` — with Step 3's subsequence-of-every-subsequence reduction applied outside Lean when `E^†` has repeated eigenvalues) together with the Step 4 heat-kernel spectral expansion (`spectral_eq`), uniform exponential remainder bound (`rem_nonneg`, `rem_le`), spatial boundedness (`pX_bddAbove`), and finite-graph spectral representation `q_spectral` of `q^†_σ`.
7. **Theorem 1.2 (`thm_sup`):** Lean combines our unconditional Proposition 4.1 (`prop_graphs`) and unconditional Lemma 4.5 (`lem_kill`) with `SupSurfaceFamily` to execute the Section 6 inductive choice of `(n_i, u_i, v_{*,i})` and conclude positivity, antitonicity, and `∀ i ≥ 1, ∃ t ≥ i, Fam.supHeatKernel M g₂ t ≥ i * Fam.supHeatKernel M g₁ (t / i)`. Constructing the inductively glued infinite surface `M = ⋃ U_i`, assuming the Proposition 5.1 limit bounds directly (without invoking `prop_limit`), proving the ball-isometry heat-kernel localization radius `ρ(ε, T)`, and proving exponential heat-kernel decay on `ℍ², W_{ℓ₁}, W_{ℓ₂}` sit in `SupSurfaceFamily`.

All six curved-surface interface structures are proved **non-vacuous** via four top-level compiled witnesses in `HeatKernelQI/Witnesses.lean`.

### Parts of the Paper Not Formalized

- Remark 3.1 (Section 3) on the general `t^{-1/2}` supremum bound for complete noncompact bounded-geometry surfaces (citing Barlow–Coulhon–Grigor'yan `[BCG]`).
- The Section 7 unweighted subdivided-tree remark (lines 523–526) and the full spectral-measure integration step applying `srw_spectral_comparison` to `P^{2n}(o, o)` on bipartite trees (lines 536–545).
- 2D smooth Riemannian surface gluing, Riemannian Brownian motion, elliptic/parabolic Harnack inequalities, Green's functions, Chen–Fukushima trace Dirichlet forms, Steps 1–3 of Proposition 5.1, Sarnak–Xue / Kelmer–Silberman congruence covers, and Riemannian ball-isometry localization (represented via explicit typed interfaces as detailed above).

## Formalized Results Summary

See [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the claim-by-claim mapping and [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof architecture and guide.

| Paper claim (version 1) | Lean declaration (`HeatKernelQI.Paper`) | Status |
| --- | --- | --- |
| Theorem 1.1 (`thm:point`) | `thm_point` | Proved given `PointwiseSurfaceFamily` |
| Theorem 1.2 (`thm:sup`) | `thm_sup` | Proved given `SupSurfaceFamily` (uses unconditional `prop_graphs`, `lem_kill`) |
| Section 1 Corollary (L84–86) | `not_heatKernelEquivLarge_of_sup_ratio` | **Proved unconditionally** |
| Lemma 2.1 (`lem:poin`, 1D core) | `lem_poin_radial` | **Proved unconditionally** (1D funnel & trap core) |
| Lemma 2.2 (`lem:sym`) | `lem_sym` | Proved given `HittingSymmetryData` |
| Lemma 2.3 (`lem:block`) | `lem_block` | Proved given `PointwiseHittingSystem` |
| Lemma 2.4 (`lem:rate`) | `lem_rate` | Proved given `0 ≤ θ ≤ 1` and `PointwiseHittingSystem` |
| Lemma 2.5 (`lem:small`) | `lem_small` | Proved given `PointwiseSurfaceFamily` (assumes `hom2_eq`, `recurrence_hit`) |
| Proposition 2.6 (`prop:decay`) | `prop_decay` | Proved given `PointwiseDecaySystem` |
| Proposition 4.1 (`prop:graphs`) | `prop_graphs` | **Proved unconditionally** |
| Lemma 4.2 (`lem:mass`) | `lem_mass` | **Proved unconditionally** |
| Lemma 4.3 (`lem:fast`) | `lem_fast` | **Proved unconditionally** |
| Lemma 4.4 (`lem:slow`) | `lem_slow` | **Proved unconditionally** |
| Lemma 4.5 (`lem:kill`) | `lem_kill` | **Proved unconditionally** |
| Proposition 5.1 (`prop:limit`) | `prop_limit` | Proved given `SurfaceLimitData` (limit/convexity half of Step 4 proved) |
| Proposition 7.1 (`prop:tree`) | `prop_tree` | **Proved unconditionally** |
| Lemma 7.2 (`lem:tc`) | `lem_tc` | Proved given `hZ_anti`, `hZc_anti` |
| Section 7 SRW Remark (L538–541) | `srw_spectral_comparison` | **Proved unconditionally** |

## How to Verify

### Prerequisites

- [elan](https://github.com/leanprover/elan) (reads `lean-toolchain` and installs Lean `v4.37.1`)
- Sufficient RAM (about 2.5 GiB peak RSS)

### Build, Axiom Print, and Comparator Verification

From this `lean/` directory, run:

```bash
./scripts/check.sh && \
lake --no-cache comparator --config=comparator.json
```

Expected output:

- `./scripts/check.sh` scans for forbidden constructs and custom axioms, builds `HeatKernelQI`, `RegistryChallenge`, and `RegistrySolution`, runs `PrintAxioms.lean` (confirming only Lean's three standard axioms on all 18 compared declarations and 4 witnesses), and prints `PASS: project builds; source policy passes; all axioms are standard.` with exit code `0`.
- `lake comparator` prints `Your solution is okay!` with exit code `0`.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).

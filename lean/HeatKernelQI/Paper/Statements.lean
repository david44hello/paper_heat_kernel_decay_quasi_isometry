-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatKernelQI.Defs
public import HeatKernelQI.FiniteMarkov
public import HeatKernelQI.IslandMass
public import HeatKernelQI.IslandFast
public import HeatKernelQI.IslandSlow
public import HeatKernelQI.PropGraphs
public import HeatKernelQI.TreeCore
public import HeatKernelQI.TimeChange
public import HeatKernelQI.PointwiseHitting
public import HeatKernelQI.PointwiseDecay
public import HeatKernelQI.SupSurface

/-!
# Paper Statements (`HeatKernelQI.Paper`)

Authoritative theorem statements for *Saloff-Coste's (2004) Heat Kernel Question
Answered: Long-Time Decay Is Not a Quasi-Isometry Invariant* (version 1).
-/

@[expose] public section

open scoped BigOperators Topology
open MeasureTheory Set

namespace HeatKernelQI.Paper

/-- **Theorem 1.1 (`thm:point`, §1):** Given `Fam : PointwiseSurfaceFamily` and `a, b > 3/2` (`ha`, `hb`),
proves pointwise heat-kernel decay exponents `-a` and `-b` for `Fam.diagHeatKernel M g₁`,
`Fam.diagHeatKernel M g₂` on `Nonempty (Fam.surfacePoint M)`. -/
theorem thm_point (Fam : PointwiseSurfaceFamily) (a b : ℝ) (ha : (3 / 2 : ℝ) < a)
    (hb : (3 / 2 : ℝ) < b) :
    ∃ (M : Fam.Surface) (g₁ g₂ : Fam.Metric) (C : ℝ),
      0 < C ∧
      Nonempty (Fam.surfacePoint M) ∧
      Fam.isConnectedCompleteBoundedGeom M g₁ ∧
      Fam.isConnectedCompleteBoundedGeom M g₂ ∧
      Fam.comparableMetrics M g₁ g₂ C ∧
      (∀ x : Fam.surfacePoint M, Filter.Tendsto
        (fun t : ℝ => Real.log (Fam.diagHeatKernel M g₁ t x) / Real.log t)
        Filter.atTop (𝓝 (-a))) ∧
      (∀ x : Fam.surfacePoint M, Filter.Tendsto
        (fun t : ℝ => Real.log (Fam.diagHeatKernel M g₂ t x) / Real.log t)
        Filter.atTop (𝓝 (-b))) :=
  HeatKernelQI.thm_point Fam a b ha hb

/-- **Theorem 1.2 (`thm:sup`, §1 & §6):** Given `Fam : SupSurfaceFamily`, combines unconditional
`prop_graphs` and `lem_kill` to prove positivity, antitonicity, and the unbounded supremum ratio
`Fam.supHeatKernel M g₂ t ≥ i * Fam.supHeatKernel M g₁ (t / i)` along `t ≥ i`. -/
theorem thm_sup (Fam : SupSurfaceFamily) :
    ∃ (M : Fam.Surface) (g₁ g₂ : Fam.Metric) (C : ℝ),
      0 < C ∧
      Fam.isConnectedCompleteBoundedGeom M g₁ ∧
      Fam.isConnectedCompleteBoundedGeom M g₂ ∧
      Fam.comparableMetrics M g₁ g₂ C ∧
      (∀ t, 0 < t → 0 < Fam.supHeatKernel M g₁ t) ∧
      (∀ s t, 0 < s → s ≤ t → Fam.supHeatKernel M g₁ t ≤ Fam.supHeatKernel M g₁ s) ∧
      (∀ i : ℕ, 1 ≤ i → ∃ t : ℝ, (i : ℝ) ≤ t ∧
        (i : ℝ) * Fam.supHeatKernel M g₁ (t / (i : ℝ)) ≤ Fam.supHeatKernel M g₂ t) :=
  HeatKernelQI.thm_sup Fam

/-- **§1 Corollary (L84–86, UNCONDITIONAL):** Given `hpos`, `hanti`, and `hratio`, proves
`¬ HeatKernelEquivLarge Φ₁ Φ₂ ∧ ¬ HeatKernelEquiv Φ₁ Φ₂` (including Saloff-Coste Definition 1.2). -/
theorem not_heatKernelEquivLarge_of_sup_ratio (Φ₁ Φ₂ : ℝ → ℝ)
    (hpos : ∀ t, 0 < t → 0 < Φ₁ t)
    (hanti : ∀ s t, 0 < s → s ≤ t → Φ₁ t ≤ Φ₁ s)
    (hratio : ∀ i : ℕ, 1 ≤ i → ∃ t : ℝ, (i : ℝ) ≤ t ∧ (i : ℝ) * Φ₁ (t / (i : ℝ)) ≤ Φ₂ t) :
    ¬ HeatKernelEquivLarge Φ₁ Φ₂ ∧ ¬ HeatKernelEquiv Φ₁ Φ₂ :=
  HeatKernelQI.not_heatKernelEquivLarge_of_sup_ratio Φ₁ Φ₂ hpos hanti hratio

/-- **Lemma 2.1 (`lem:poin`, §2.2, 1D analytic core, UNCONDITIONAL):** For `C¹` `u` (`HasDerivAt`,
`ContinuousOn u'`), proves weighted Hardy–Poincaré on `[3, R]` (`3 ≤ R`, `u R = 0`) and Poincaré on `[0, ℓ]` (`1 ≤ ℓ`). -/
theorem lem_poin_radial :
    (∀ (u u' : ℝ → ℝ) (R : ℝ), 3 ≤ R →
      (∀ s ∈ Icc 3 R, HasDerivAt u (u' s) s) → ContinuousOn u' (Icc 3 R) → u R = 0 →
      (∫ s in (3 : ℝ)..R, (u s) ^ 2 * Real.exp s) ≤
        4 * (∫ s in (3 : ℝ)..R, (u' s) ^ 2 * Real.exp s) ∧
      (u 3) ^ 2 * Real.exp 3 ≤
        4 * (∫ s in (3 : ℝ)..R, (u' s) ^ 2 * Real.exp s)) ∧
    (∀ (u u' : ℝ → ℝ) (ℓ : ℝ), 1 ≤ ℓ →
      (∀ s ∈ Icc 0 ℓ, HasDerivAt u (u' s) s) → ContinuousOn u' (Icc 0 ℓ) →
      (∫ s in (0 : ℝ)..ℓ, (u s) ^ 2) ≤
        2 * ℓ * (u 0) ^ 2 + ℓ ^ 2 * (∫ s in (0 : ℝ)..ℓ, (u' s) ^ 2)) :=
  HeatKernelQI.lem_poin_radial

/-- **Lemma 2.2 (`lem:sym`, §2.3):** Given `D : HittingSymmetryData`, proves hitting-probability
symmetry `C⁻¹ F(1, k) ≤ F(k, 1) ≤ C F(1, k)` for all `k ≥ 2`. -/
theorem lem_sym (D : HittingSymmetryData) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → C⁻¹ * D.F 1 k ≤ D.F k 1 ∧ D.F k 1 ≤ C * D.F 1 k :=
  HeatKernelQI.lem_sym D

/-- **Lemma 2.3 (`lem:block`, §2.3):** Given `θ : ℝ` and `S : PointwiseHittingSystem θ`, proves
Fekete decay rates `A_b > 0` and uniform pure-block hitting estimates for all pure blocks `[j, l)`. -/
theorem lem_block {θ : ℝ} (S : PointwiseHittingSystem θ) :
    (∀ b : Bool, 0 < homDecayRate (S.Fhom b) ∧
      ∀ n : ℕ, 1 ≤ n →
        S.fhom b n ≤ Real.exp (-(homDecayRate (S.Fhom b)) * (n : ℝ)) ∧
        Real.exp (-(homDecayRate (S.Fhom b)) * (n : ℝ)) ≤ S.Fhom b n ∧
        S.Fhom b n ≤ S.H * Real.exp (-(homDecayRate (S.Fhom b)) * (n : ℝ))) ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : Bool) (j l : ℕ), 1 ≤ j → j < l →
        (∀ m, j ≤ m → m < l → pieceKind θ m = if b then .P2 else .P1) →
        C⁻¹ * Real.exp (-(homDecayRate (S.Fhom b)) * ((l - j : ℕ) : ℝ)) ≤ S.fCirc j l ∧
        S.fCirc j l ≤ S.F j l ∧
        S.F j l ≤ C * Real.exp (-(homDecayRate (S.Fhom b)) * ((l - j : ℕ) : ℝ)) ∧
        C⁻¹ * Real.exp (-(homDecayRate (S.Fhom b)) * ((l - j : ℕ) : ℝ)) ≤ S.fCirc l j ∧
        S.fCirc l j ≤ S.F l j ∧
        S.F l j ≤ C * Real.exp (-(homDecayRate (S.Fhom b)) * ((l - j : ℕ) : ℝ)) :=
  HeatKernelQI.lem_block S

/-- **Lemma 2.4 (`lem:rate`, §2.3):** Given `0 ≤ θ ≤ 1` (`hθ0`, `hθ1`) and
`S : PointwiseHittingSystem θ`, proves the sparse block schedule hitting rate `exp(-A k + O(√k))`
for all `k ≥ 2`. -/
theorem lem_rate {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (S : PointwiseHittingSystem θ) :
    let A₁ := homDecayRate (S.Fhom false)
    let A₂ := homDecayRate (S.Fhom true)
    let A := (1 - θ) * A₁ + θ * A₂
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      Real.exp (-A * (k : ℝ) - C * Real.sqrt (k : ℝ)) ≤ S.fCirc 1 k ∧
      S.F 1 k ≤ Real.exp (-A * (k : ℝ) + C * Real.sqrt (k : ℝ)) ∧
      Real.exp (-A * (k : ℝ) - C * Real.sqrt (k : ℝ)) ≤ S.fCirc k 1 ∧
      S.F k 1 ≤ Real.exp (-A * (k : ℝ) + C * Real.sqrt (k : ℝ)) :=
  HeatKernelQI.lem_rate hθ0 hθ1 S

/-- **Lemma 2.5 (`lem:small`, §2.4):** Given `Fam : PointwiseSurfaceFamily` (which assumes
`A_2`'s `ℓ`-independence `hom2_eq`, `hom1_eq`, and `recurrence_hit`), proves `A_2 > 0` and
`A_1(ℓ) → 0` as `ℓ → ∞`. -/
theorem lem_small (Fam : PointwiseSurfaceFamily) :
    0 < homDecayRate Fam.Fhom2 ∧
    Filter.Tendsto (fun ℓ : ℝ => homDecayRate (Fam.Fhom1 ℓ)) Filter.atTop (𝓝 0) :=
  HeatKernelQI.lem_small Fam

/-- **Proposition 2.6 (`prop:decay`, §2.4 & §3):** Given `θ Λ : ℝ`, `D : PointwiseDecaySystem θ Λ`,
and `x : D.Point`, proves pointwise decay exponent `-3/2 - A / log Λ` for `D.p t x` as `t → ∞`. -/
theorem prop_decay {θ Λ : ℝ} (D : PointwiseDecaySystem θ Λ) (x : D.Point) :
    let A₁ := homDecayRate (D.hit.Fhom false)
    let A₂ := homDecayRate (D.hit.Fhom true)
    let A := (1 - θ) * A₁ + θ * A₂
    Filter.Tendsto (fun t : ℝ => Real.log (D.p t x) / Real.log t)
      Filter.atTop (𝓝 (-(3 / 2 : ℝ) - A / Real.log Λ)) :=
  HeatKernelQI.prop_decay D x

/-- **Proposition 4.1 (`prop:graphs`, §4, UNCONDITIONAL):** Finite connected multigraphs `Γ_n`
with weights in `{1, 2}` and sensitive heat kernel. -/
theorem prop_graphs :
    ∃ (C₀ : ℝ) (V : ℕ → Type)
      (_instF : ∀ n, Fintype (V n)) (_instD : ∀ n, DecidableEq (V n))
      (_instNE : ∀ n, Nonempty (V n))
      (G : ∀ n, FiniteMultiGraph (V n))
      (w₁ w₂ : ∀ n, (G n).Edge → ℝ)
      (s : ℕ → ℝ),
      0 < C₀ ∧
      (∀ n, (G n).toSimpleGraph.Connected) ∧
      Filter.Tendsto (fun n => (Fintype.card (V n) : ℝ)) Filter.atTop Filter.atTop ∧
      (∀ n e, w₁ n e = 1 ∨ w₁ n e = 2) ∧
      (∀ n e, w₂ n e = 1 ∨ w₂ n e = 2) ∧
      (∀ n, 0 < s n) ∧
      (∀ i : ℕ, 1 ≤ i → ∀ᶠ n in Filter.atTop,
        ∀ (u : V n) (t : ℝ), s n / (i : ℝ) ≤ t →
          graphHeatKernel (G n) (w₁ n) t u u ≤ C₀ / (Fintype.card (V n) : ℝ)) ∧
      Filter.Tendsto
        (fun n => (Fintype.card (V n) : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun u => graphHeatKernel (G n) (w₂ n) (s n) u u))
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => s n / (Fintype.card (V n) : ℝ)) Filter.atTop (𝓝 0) :=
  HeatKernelQI.prop_graphs

/-- **Lemma 4.2 (`lem:mass`, §4.1, UNCONDITIONAL):** `N / μ(o_i) ≤ exp(C₁ k_i)`. -/
theorem lem_mass :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (i : Fin n),
        (islandTotalMass n : ℝ) / (islandMass n (islandOrigin n i) : ℝ) ≤
          Real.exp (C₁ * (islandK n (i.1 + 1) : ℝ)) :=
  HeatKernelQI.lem_mass

/-- **Lemma 4.3 (`lem:fast`, §4.1, UNCONDITIONAL):** Fast mixing bound `p̂_t^(1)(z, z) ≤ C₂ / N`. -/
theorem lem_fast :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (z : IslandState n) (t : ℝ),
        C₂ * (islandTStar n : ℝ) ≤ t →
        islandKernel n false t z z ≤ C₂ / (islandTotalMass n : ℝ) :=
  HeatKernelQI.lem_fast

/-- **Lemma 4.4 (`lem:slow`, §4.1, UNCONDITIONAL):** Slow exit `P_{o_n}^(2)(T_ω > (n-1)t_*/10) → 1`. -/
theorem lem_slow :
    Filter.Tendsto
      (fun n : ℕ =>
        if h : 2 ≤ n then
          islandSurvProb n (Nat.lt_of_lt_of_le Nat.two_pos h) true (((n : ℝ) - 1) * (islandTStar n : ℝ) / 10)
        else 0)
      Filter.atTop (𝓝 1) :=
  HeatKernelQI.lem_slow

/-- **Lemma 4.5 (`lem:kill`, §4.3, UNCONDITIONAL):** Given any finite nonempty multigraph
`(G, w)` with nonnegative weights (`hw : ∀ e, 0 ≤ w e`), vertex `u`, and `s > 0`, killing at one
vertex `vStar` satisfies `q^† ≤ q` and `∃ vStar, (1 - s / |V|) q_s(u, u) ≤ q^†_s(u, u)`. -/
theorem lem_kill {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : FiniteMultiGraph V) (w : G.Edge → ℝ) (hw : ∀ e, 0 ≤ w e)
    (u : V) (s : ℝ) (hs : 0 < s) :
    (∀ vStar x y, killedHeatKernel G w vStar s x y ≤ graphHeatKernel G w s x y) ∧
    ∃ vStar : V,
      (1 - s / (Fintype.card V : ℝ)) * graphHeatKernel G w s u u ≤
        killedHeatKernel G w vStar s u u :=
  HeatKernelQI.lem_kill G w hw u s hs

/-- **Proposition 5.1 (`prop:limit`, §5.1):** Given a finite nonempty multigraph `(G, w)` with
nonnegative weights (`hw : ∀ e, 0 ≤ w e`), `vStar : V`, `D : SurfaceLimitData G w vStar`, and
`0 < σ₀ < σ₁` (`hσ₀`, `hσ`), proves uniform and deep-point heat-kernel convergence on `X_m`. -/
theorem prop_limit {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : FiniteMultiGraph V) (w : G.Edge → ℝ) (hw : ∀ e, 0 ≤ w e) (vStar : V)
    (D : SurfaceLimitData G w vStar) (σ₀ σ₁ : ℝ) (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ₁) :
    (∀ u : V, ∀ σ ∈ Set.Icc σ₀ σ₁,
      Filter.Tendsto (fun m => D.a m * D.pX m (D.a m * σ / D.κ) (D.deepPoint u m))
        Filter.atTop (𝓝 (killedHeatKernel G w vStar σ u u))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in Filter.atTop,
      ∀ σ ∈ Set.Icc σ₀ σ₁,
        |D.a m * (⨆ x : D.X m, D.pX m (D.a m * σ / D.κ) x) -
          Finset.univ.sup' Finset.univ_nonempty (fun u => killedHeatKernel G w vStar σ u u)| < ε) :=
  HeatKernelQI.prop_limit G w hw vStar D σ₀ σ₁ hσ₀ hσ

/-- **Proposition 7.1 (`prop:tree`, §7, UNCONDITIONAL):** For every `ε > 0` (`hε`), constructs an
infinite countable tree `G` of degree `≤ 5` with two symmetric edge weights in `{1, 1 + ε}` and
exponentially separated `ℓ²` return probabilities. -/
theorem prop_tree (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (_ : Countable V) (_ : DecidableEq V) (G : SimpleGraph V)
      (instN : ∀ v, Fintype (G.neighborSet v))
      (a b : V → V → ℝ) (o : V) (ϱ c : ℝ) (L : ℕ → ℕ)
      (hdeg : ∀ v, (G.neighborFinset v).card ≤ 5)
      (ha_bdd : ∀ u v, |a u v| ≤ 1 + ε)
      (hb_bdd : ∀ u v, |b u v| ≤ 1 + ε),
      G.IsTree ∧
      IsEdgeWeightOn G a 1 (1 + ε) ∧
      IsEdgeWeightOn G b 1 (1 + ε) ∧
      1 < ϱ ∧ 0 < c ∧
      Filter.Tendsto L Filter.atTop Filter.atTop ∧
      (∀ i, 0 < L i) ∧
      ∀ i (s t : ℝ), 1 ≤ s → s ≤ (L i : ℝ) ^ 4 → (L i : ℝ) ^ 3 ≤ t →
        c * ((L i : ℝ) ^ 6)⁻¹ * ϱ ^ (L i) *
            graphL2HeatKernel G b 5 (1 + ε) (add_nonneg zero_le_one hε.le) hdeg hb_bdd t o o ≤
          graphL2HeatKernel G a 5 (1 + ε) (add_nonneg zero_le_one hε.le) hdeg ha_bdd s o o :=
  HeatKernelQI.prop_tree ε hε

/-- **Lemma 7.2 (`lem:tc`, §7):** Given probability space `(Ω, μ)`, `0 < c ≤ C` (`hc`, `hC`),
`B` with `hB0`, bi-Lipschitz `hB_lip`, `hrel`, measurability (`hZ_meas`, `hZc_meas`), antitonicity
(`hZ_anti`, `hZc_anti`), and `s > 0` (`hs`), proves `P(Z_s = u) ≤ (2 C / c) P(Ž_{c s / 2} = u)`. -/
theorem lem_tc {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z Zcheck : ℝ → Ω → S) (B : Ω → ℝ → ℝ) (u : S) (c C : ℝ)
    (hc : 0 < c) (hC : c ≤ C)
    (hB0 : ∀ ω, B ω 0 = 0)
    (hB_lip : ∀ ω a b, 0 ≤ a → a ≤ b → c * (b - a) ≤ B ω b - B ω a ∧ B ω b - B ω a ≤ C * (b - a))
    (hrel : ∀ r ω, 0 ≤ r → Z r ω = Zcheck (B ω r) ω)
    (hZ_meas : Measurable (fun p : ℝ × Ω => Z p.1 p.2 = u))
    (hZc_meas : Measurable (fun p : ℝ × Ω => Zcheck p.1 p.2 = u))
    (hZ_anti : ∀ s t, 0 < s → s ≤ t → μ.real {ω | Z t ω = u} ≤ μ.real {ω | Z s ω = u})
    (hZc_anti : ∀ s t, 0 < s → s ≤ t → μ.real {ω | Zcheck t ω = u} ≤ μ.real {ω | Zcheck s ω = u})
    (s : ℝ) (hs : 0 < s) :
    μ.real {ω | Z s ω = u} ≤ (2 * C / c) * μ.real {ω | Zcheck (c * s / 2) ω = u} :=
  HeatKernelQI.lem_tc μ Z Zcheck B u c C hc hC hB0 hB_lip hrel
    hZ_meas hZc_meas hZ_anti hZc_anti s hs

/-- **§7 SRW Spectral Comparison (L538–541, UNCONDITIONAL):** For all `ξ : ℝ` with `|ξ| ≤ 1` (`hξ`)
and all `n : ℕ`, proves pointwise spectral bounds linking `P^{2n}(o, o)` to `H_r = exp(-r(I - P))`. -/
theorem srw_spectral_comparison (ξ : ℝ) (hξ : |ξ| ≤ 1) (n : ℕ) :
    ξ ^ (2 * n) ≤ Real.exp (-(2 * (n : ℝ)) * (1 - |ξ|)) ∧
    Real.exp (-(4 * (n : ℝ)) * (1 - ξ)) ≤ ξ ^ (2 * n) + Real.exp (-(2 * (n : ℝ))) :=
  HeatKernelQI.srw_spectral_comparison ξ hξ n

end HeatKernelQI.Paper

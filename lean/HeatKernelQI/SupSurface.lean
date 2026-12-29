-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatKernelQI.Defs
public import HeatKernelQI.FiniteMarkov
public import HeatKernelQI.PropGraphs
import Mathlib.Tactic.Choose

/-!
# Slow Walks on Surfaces and Theorem 1.2 (§§5–6)

Proves:
- **Proposition 5.1** (`prop:limit`, Step 4): uniform convergence
  `a_m sup_{x ∈ X_m} p_{X_m}(a_m σ / κ, x, x) → max_u q^†_σ(u, u)` on `[σ₀, σ₁]` and pointwise
  convergence `a_m p_{X_m}(a_m σ / κ, x_m ∈ Σ^u) → q^†_σ(u, u)` at deep points.
- **Theorem 1.2** (`thm:sup`, §6): combining our unconditional Proposition 4.1 (`prop:graphs`) and
  Lemma 4.5 (`lem:kill`) with `SupSurfaceFamily`, constructs a connected surface `M` with two
  comparable complete bounded-geometry metrics `g₁, g₂` whose suprema `Φ₁, Φ₂` satisfy
  `∀ i ≥ 1, ∃ t ≥ i, Φ₂(t) ≥ i * Φ₁(t / i)` and hence `¬ HeatKernelEquivLarge Φ₁ Φ₂`
  (and `¬ HeatKernelEquiv Φ₁ Φ₂`).
-/

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace HeatKernelQI

private lemma finite_max_attained {V : Type*} [Fintype V] [Nonempty V]
    (f : V → ℝ) :
    ∃ u, Finset.univ.sup' Finset.univ_nonempty f = f u := by
  obtain ⟨u, hu, hmax⟩ :=
    Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨u, le_antisymm ?_ (Finset.le_sup' f hu)⟩
  apply Finset.sup'_le
  exact hmax

private lemma subprobability_sq {V : Type*} [Fintype V]
    (y ξ : V → ℝ) (hξ : ∀ v, 0 ≤ ξ v) (hmass : ∑ v, ξ v ≤ 1) :
    (∑ v, y v * ξ v) ^ 2 ≤ ∑ v, ξ v * (y v) ^ 2 := by
  let z := ∑ v, y v * ξ v
  have h :
      (∑ v, (y v * ξ v) * (2 * z)) ≤
        ∑ v, (ξ v * (y v) ^ 2 + ξ v * z ^ 2) := by
    apply Finset.sum_le_sum
    intro v _
    nlinarith only [mul_nonneg (hξ v) (sq_nonneg (y v - z))]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul] at h
  change z * (2 * z) ≤ (∑ v, ξ v * (y v) ^ 2) + (∑ v, ξ v) * z ^ 2 at h
  change z ^ 2 ≤ _
  nlinarith only [h, mul_le_mul_of_nonneg_right hmass (sq_nonneg z)]

private lemma exp_tail_bound {a c d C ε : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hε : 0 < ε)
    (hc : 2 * (d * a) ≤ c) (hlarge : C / (ε * d ^ 2) < a) :
    a * (C * Real.exp (-c)) < ε := by
  have h₁ : d * a ≤ Real.exp (d * a) := by
    linarith [Real.add_one_le_exp (d * a)]
  have h₂ : (d * a) ^ 2 ≤ Real.exp c := by
    calc
      (d * a) ^ 2 ≤ Real.exp (d * a) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hd.le ha.le) h₁ 2
      _ = Real.exp (d * a + d * a) := by rw [Real.exp_add, sq]
      _ ≤ Real.exp c := Real.exp_le_exp.mpr (by linarith only [hc])
  rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos c)).mpr
  calc
    a * C < a * (a * (ε * d ^ 2)) :=
      mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp hlarge) ha
    _ = ε * (d * a) ^ 2 := by ring
    _ ≤ ε * Real.exp c := mul_le_mul_of_nonneg_left h₂ hε.le

private lemma eventually_below_with_error {f g : ℕ → ℝ} {a b ε : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (hab : a ≤ b) (hε : 0 < ε) :
    ∀ᶠ n in atTop, f n < g n + ε := by
  have h := (hf.sub hg).eventually
    (Iio_mem_nhds (show a - b < ε by linarith))
  filter_upwards [h] with n hn
  change f n - g n < ε at hn
  linarith

private lemma compact_uniform {X : ℕ → Type*} {l r : ℝ}
    (P : ∀ m, ℝ → X m → Prop)
    (hP : ∀ (p : ℕ → ℕ), StrictMono p →
      ∀ (s : ℕ → ℝ) (t : ℝ), t ∈ Set.Icc l r →
      Tendsto s atTop (𝓝 t) →
      ∀ x : ∀ k, X (p k), ∃ k, P (p k) (s k) (x k)) :
    ∀ᶠ m in atTop, ∀ σ ∈ Set.Icc l r, ∀ x : X m, P m σ x := by
  classical
  rw [eventually_atTop]
  by_contra! h
  choose f hf using h
  choose s hs using fun n => (hf n).2
  choose x hx using fun n => (hs n).2
  let g : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ a => f a + 1)
  have hg : StrictMono (f ∘ g) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact Nat.lt_of_succ_le (hf (g (n + 1))).1
  have hmem : ∀ k, (s ∘ g) k ∈ Set.Icc l r := fun k => (hs (g k)).1
  obtain ⟨t, ht, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  obtain ⟨k, hk⟩ := hP ((f ∘ g) ∘ φ) (hg.comp hφ) ((s ∘ g) ∘ φ)
    t ht hlim (fun n => x (g (φ n)))
  exact hx (g (φ k)) hk

section SpectralLimit

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  {G : FiniteMultiGraph V} {w : G.Edge → ℝ} {vStar : V}
  (D : SurfaceLimitData G w vStar)

private lemma spectral_diagonal {σ : ℝ} (hσ : 0 < σ) (u : V) :
    (∑ j : Fin D.N, Real.exp (-(D.nu j) * σ) * (D.b j u) ^ 2) =
      killedHeatKernel G w vStar σ u u := by
  have h := D.q_spectral σ (fun v => if v = u then 1 else 0) hσ
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  simpa [ite_mul] using h

private lemma spectral_subprobability_bound {σ : ℝ} (hσ : 0 < σ)
    (ξ : V → ℝ) (hξ : ∀ v, 0 ≤ ξ v) (hmass : ∑ v, ξ v ≤ 1) :
    (∑ j : Fin D.N, Real.exp (-(D.nu j) * σ) *
      (∑ v : V, D.b j v * ξ v) ^ 2) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun u => killedHeatKernel G w vStar σ u u) := by
  let q := Finset.univ.sup' Finset.univ_nonempty
    (fun u => killedHeatKernel G w vStar σ u u)
  have hqv (v : V) : killedHeatKernel G w vStar σ v v ≤ q :=
    Finset.le_sup' (fun u => killedHeatKernel G w vStar σ u u) (Finset.mem_univ v)
  have hq : 0 ≤ q := by
    refine le_trans ?_ (hqv vStar)
    rw [← spectral_diagonal D hσ vStar]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  calc
    (∑ j : Fin D.N, Real.exp (-(D.nu j) * σ) *
          (∑ v : V, D.b j v * ξ v) ^ 2) ≤
        ∑ j : Fin D.N, Real.exp (-(D.nu j) * σ) *
          (∑ v : V, ξ v * (D.b j v) ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (subprobability_sq (D.b j) ξ hξ hmass) (Real.exp_pos _).le
    _ = ∑ v : V, ξ v *
        (∑ j : Fin D.N, Real.exp (-(D.nu j) * σ) * (D.b j v) ^ 2) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ v : V, ξ v * killedHeatKernel G w vStar σ v v := by
      apply Finset.sum_congr rfl
      intro v _
      rw [spectral_diagonal D hσ v]
    _ ≤ ∑ v : V, ξ v * q := by
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left (hqv v) (hξ v)
    _ = (∑ v : V, ξ v) * q := by rw [Finset.sum_mul]
    _ ≤ q := by simpa using mul_le_mul_of_nonneg_right hmass hq

private lemma eventually_large_time {r : ℝ} (hr : 0 < r) :
    ∀ᶠ m in atTop, ∀ σ : ℝ, r ≤ σ → 1 ≤ D.a m * σ / D.κ := by
  filter_upwards [D.ha_top.eventually (eventually_ge_atTop (D.κ / r))] with m hm
  intro σ hσ
  rw [le_div_iff₀ D.hκ, one_mul]
  exact ((div_le_iff₀ hr).mp hm).trans
    (mul_le_mul_of_nonneg_left hσ (D.ha_pos m).le)

private lemma spectral_limit_along
    (p : ℕ → ℕ) (hp : Tendsto p atTop atTop)
    (s : ℕ → ℝ) {t : ℝ} (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t))
    (x : ∀ k, D.X (p k)) (b : Fin D.N → ℝ)
    (hx : ∀ j : Fin D.N,
      Tendsto (fun k => D.psi (p k) j (x k)) atTop (𝓝 (b j))) :
    Tendsto
      (fun k => D.a (p k) *
        D.pX (p k) (D.a (p k) * s k / D.κ) (x k))
      atTop
      (𝓝 (∑ j : Fin D.N, Real.exp (-(D.nu j) * t) * (b j) ^ 2)) := by
  let τ : ℕ → ℝ := fun k => D.a (p k) * s k / D.κ
  have hlower : ∀ᶠ k in atTop, t / 2 ≤ s k := by
    filter_upwards [hs.eventually (Ioi_mem_nhds (half_lt_self ht))] with k hk
    exact le_of_lt hk
  have htime : ∀ᶠ k in atTop, 1 ≤ τ k := by
    filter_upwards [hp.eventually (eventually_large_time D (half_pos ht)),
      hlower] with k h hk
    exact h (s k) hk
  have hrem : Tendsto (fun k => D.a (p k) * D.rem (p k) (τ k) (x k))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let d := D.c₁ * (t / 2) / D.κ / 2
    have hd : 0 < d := by
      have hc := D.hc₁
      have hk := D.hκ
      dsimp [d]
      positivity
    have hlarge := (D.ha_top.comp hp).eventually
      (eventually_gt_atTop (D.C_rem / (ε * d ^ 2)))
    filter_upwards [htime, hlower, hlarge] with k hk hsk hak
    have ha := D.ha_pos (p k)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg ha.le (D.rem_nonneg (p k) (τ k) (x k) hk))]
    refine lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (D.rem_le (p k) (τ k) (x k) hk) ha.le) ?_
    rw [neg_mul]
    refine exp_tail_bound ha hd hε ?_ hak
    calc
      2 * (d * D.a (p k)) =
          D.c₁ * (D.a (p k) * (t / 2) / D.κ) := by
        dsimp [d]
        ring
      _ ≤ D.c₁ * τ k := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsk ha.le) D.hκ.le) D.hc₁.le
  have hterm (j : Fin D.N) :
      Tendsto
        (fun k => Real.exp (-(D.lam (p k) j) * τ k) *
          (D.psi (p k) j (x k)) ^ 2)
        atTop (𝓝 (Real.exp (-(D.nu j) * t) * (b j) ^ 2)) := by
    have hex : Tendsto (fun k => -(D.lam (p k) j) * τ k)
        atTop (𝓝 (-(D.nu j) * t)) := by
      have h := ((((D.lam_tendsto j).comp hp).neg.mul hs).div_const D.κ)
      have he : -(D.κ * D.nu j) * t / D.κ = -(D.nu j) * t := by
        rw [div_eq_iff D.hκ.ne']
        ring
      rw [he] at h
      refine h.congr' (Eventually.of_forall fun k => ?_)
      dsimp [Function.comp, τ]
      ring
    exact ((Real.continuous_exp.tendsto _).comp hex).mul ((hx j).pow 2)
  have hmain (S : Finset (Fin D.N)) :
      Tendsto
        (fun k => ∑ j ∈ S, Real.exp (-(D.lam (p k) j) * τ k) *
          (D.psi (p k) j (x k)) ^ 2)
        atTop (𝓝 (∑ j ∈ S, Real.exp (-(D.nu j) * t) * (b j) ^ 2)) := by
    induction S using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact tendsto_const_nhds
    | @insert j S hj ih =>
        simp only [Finset.sum_insert hj]
        exact (hterm j).add ih
  have htotal := (hmain Finset.univ).add hrem
  rw [add_zero] at htotal
  refine htotal.congr' ?_
  filter_upwards [htime] with k hk
  exact (D.spectral_eq (p k) (τ k) (x k) hk).symm

private lemma deep_limit_along
    (p : ℕ → ℕ) (hp : Tendsto p atTop atTop)
    (s : ℕ → ℝ) {t : ℝ} (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t))
    (u : V) :
    Tendsto
      (fun k => D.a (p k) *
        D.pX (p k) (D.a (p k) * s k / D.κ) (D.deepPoint u (p k)))
      atTop (𝓝 (killedHeatKernel G w vStar t u u)) := by
  rw [← spectral_diagonal D ht u]
  exact spectral_limit_along D p hp s ht hs
    (fun k => D.deepPoint u (p k)) (fun j => D.b j u)
    (fun j => (D.deep_tendsto u j).comp hp)

private lemma uniform_point_bounds
    (σ₀ σ₁ : ℝ) (hσ₀ : 0 < σ₀) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ σ ∈ Set.Icc σ₀ σ₁, ∀ x : D.X m,
      (∀ u : V, killedHeatKernel G w vStar σ u u <
        D.a m * D.pX m (D.a m * σ / D.κ) (D.deepPoint u m) + ε) ∧
      D.a m * D.pX m (D.a m * σ / D.κ) x <
        Finset.univ.sup' Finset.univ_nonempty
          (fun u => killedHeatKernel G w vStar σ u u) + ε / 2 := by
  apply compact_uniform (X := D.X)
  intro p hp s t ht hs x
  obtain ⟨φ, ξ, hφ, hξ, hmass, hψ⟩ := D.pointed_subseq p hp x
  let r := p ∘ φ
  let z := s ∘ φ
  have hr : Tendsto r atTop atTop := (hp.comp hφ).tendsto_atTop
  have hz : Tendsto z atTop (𝓝 t) := hs.comp hφ.tendsto_atTop
  have htpos : 0 < t := hσ₀.trans_le ht.1
  have hcont (u : V) :
      Tendsto (fun k => killedHeatKernel G w vStar (z k) u u)
        atTop (𝓝 (killedHeatKernel G w vStar t u u)) := by
    exact ((hasDerivAt_matExp_smul (killedGenerator G w vStar)
      t u u).1.continuousAt.tendsto).comp hz
  have hlo : ∀ᶠ k in atTop, ∀ u : V,
      killedHeatKernel G w vStar (z k) u u <
        D.a (r k) * D.pX (r k) (D.a (r k) * z k / D.κ)
          (D.deepPoint u (r k)) + ε := by
    apply Filter.eventually_all.mpr
    intro u
    exact eventually_below_with_error (hcont u)
      (deep_limit_along D r hr z htpos hz u) le_rfl hε
  have hup := spectral_limit_along D r hr z htpos hz
    (fun k => x (φ k)) (fun j => ∑ v : V, D.b j v * ξ v) hψ
  obtain ⟨u, hu⟩ := finite_max_attained
    (fun u => killedHeatKernel G w vStar t u u)
  have hbound := spectral_subprobability_bound D htpos ξ hξ hmass
  rw [hu] at hbound
  have hupper := eventually_below_with_error hup (hcont u) hbound (half_pos hε)
  obtain ⟨k, hk₁, hk₂⟩ := (hlo.and hupper).exists
  refine ⟨φ k, hk₁, lt_of_lt_of_le hk₂ ?_⟩
  exact add_le_add
    (Finset.le_sup' (fun v => killedHeatKernel G w vStar (z k) v v)
      (Finset.mem_univ u)) le_rfl

end SpectralLimit

/-- **Proposition 5.1 (`prop:limit`):** Let `(G, w, vStar)` be a finite weighted multigraph with
nonnegative weights, `D : SurfaceLimitData G w vStar`, and `0 < σ₀ < σ₁`. Then:
1. For every `u : V` and `σ ∈ [σ₀, σ₁]`, `a_m * p_{X_m}(a_m σ / κ, deepPoint u m) → q^†_σ(u, u)`.
2. `a_m * sup_{x ∈ X_m} p_{X_m}(a_m σ / κ, x, x) → max_u q^†_σ(u, u)` uniformly on `[σ₀, σ₁]`. -/
theorem prop_limit {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : FiniteMultiGraph V) (w : G.Edge → ℝ) (hw : ∀ e, 0 ≤ w e) (vStar : V)
    (D : SurfaceLimitData G w vStar) (σ₀ σ₁ : ℝ) (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ₁) :
    (∀ u : V, ∀ σ ∈ Set.Icc σ₀ σ₁,
      Filter.Tendsto (fun m => D.a m * D.pX m (D.a m * σ / D.κ) (D.deepPoint u m))
        Filter.atTop (𝓝 (killedHeatKernel G w vStar σ u u))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in Filter.atTop,
      ∀ σ ∈ Set.Icc σ₀ σ₁,
        |D.a m * (⨆ x : D.X m, D.pX m (D.a m * σ / D.κ) x) -
          Finset.univ.sup' Finset.univ_nonempty (fun u => killedHeatKernel G w vStar σ u u)| < ε) := by
  constructor
  · intro u σ hmem
    exact deep_limit_along D id tendsto_id (fun _ => σ)
      (hσ₀.trans_le hmem.1) tendsto_const_nhds u
  · intro ε hε
    filter_upwards [uniform_point_bounds D σ₀ σ₁ hσ₀ ε hε,
      eventually_large_time D hσ₀] with m hm htime
    intro σ hmem
    let τ := D.a m * σ / D.κ
    let q := Finset.univ.sup' Finset.univ_nonempty
      (fun u => killedHeatKernel G w vStar σ u u)
    have hτ : 1 ≤ τ := htime σ hmem.1
    letI : Nonempty (D.X m) := D.hX_ne m
    have hsup : D.a m * (⨆ x : D.X m, D.pX m τ x) ≤ q + ε / 2 := by
      rw [mul_comm (D.a m), ← le_div_iff₀ (D.ha_pos m)]
      apply ciSup_le
      intro x
      rw [le_div_iff₀ (D.ha_pos m), mul_comm _ (D.a m)]
      exact (hm σ hmem x).2.le
    obtain ⟨u, hu⟩ := finite_max_attained
      (fun u => killedHeatKernel G w vStar σ u u)
    have hlo : q < D.a m * (⨆ x : D.X m, D.pX m τ x) + ε := by
      rw [show q = killedHeatKernel G w vStar σ u u from hu]
      refine lt_of_lt_of_le ((hm σ hmem (D.deepPoint u m)).1 u) ?_
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (le_ciSup (D.pX_bddAbove m τ hτ) (D.deepPoint u m))
          (D.ha_pos m).le) le_rfl
    change |D.a m * (⨆ x : D.X m, D.pX m τ x) - q| < ε
    rw [abs_lt]
    constructor <;> linarith only [hlo, hsup, hε]

private lemma localization_ratio
    {C N i a q₁ q₂ p₁ p₂ d f₁ f₂ : ℝ}
    (hC : 0 < C) (hN : 0 < N) (hi : 1 ≤ i) (ha : 0 < a)
    (hq₁ : q₁ ≤ C / N) (hq₂ : 8 * C * i / N ≤ q₂)
    (hp₁ : p₁ ≤ q₁ / a + C / (a * N))
    (hp₂ : q₂ / a - C / (a * N) ≤ p₂)
    (hd : d ≤ C / (a * N))
    (hf₁ : f₁ ≤ max p₁ d + C / (a * N))
    (hf₂ : p₂ - C / (a * N) ≤ f₂) :
    i * f₁ ≤ f₂ := by
  let ε := C / (a * N)
  have hε : 0 < ε := div_pos hC (mul_pos ha hN)
  have hi₀ : 0 ≤ i := zero_le_one.trans hi
  have hq₁' : q₁ / a ≤ ε := by
    calc
      q₁ / a ≤ C / N / a := div_le_div_of_nonneg_right hq₁ ha.le
      _ = ε := by
        dsimp [ε]
        rw [div_div, mul_comm N a]
  have hq₂' : 8 * i * ε ≤ q₂ / a := by
    calc
      8 * i * ε = 8 * C * i / N / a := by
        dsimp [ε]
        rw [div_div, mul_comm N a]
        ring
      _ ≤ q₂ / a := div_le_div_of_nonneg_right hq₂ ha.le
  have hp₁' : p₁ ≤ ε + ε :=
    hp₁.trans (add_le_add hq₁' le_rfl)
  have hp₂' : 8 * i * ε - ε ≤ p₂ :=
    (sub_le_sub hq₂' le_rfl).trans hp₂
  have hd' : d ≤ ε + ε :=
    hd.trans (le_add_of_nonneg_right hε.le)
  have hf₁' : f₁ ≤ (ε + ε) + ε :=
    hf₁.trans (add_le_add (max_le hp₁' hd') le_rfl)
  calc
    i * f₁ ≤ i * ((ε + ε) + ε) :=
      mul_le_mul_of_nonneg_left hf₁' hi₀
    _ ≤ 8 * i * ε - ε - ε := by
      nlinarith only [mul_le_mul_of_nonneg_right hi hε.le, hε]
    _ ≤ p₂ - ε := sub_le_sub hp₂' le_rfl
    _ ≤ f₂ := hf₂

/-- **Theorem 1.2 (`thm:sup`):** Given any `SupSurfaceFamily` (using our unconditional
`prop_graphs` and `lem_kill`), there exist a connected complete bounded-geometry surface `M` with
two comparable metrics `g₁, g₂` (`C⁻¹ g₁ ≤ g₂ ≤ C g₁`) whose suprema `Φ₁, Φ₂` satisfy:
1. `Φ₁` is antitone on `(0, ∞)`.
2. For every integer `i ≥ 1`, there exists `t ≥ i` with `Φ₂(t) ≥ i * Φ₁(t / i)`.
3. Consequently `¬ HeatKernelEquivLarge Φ₁ Φ₂` (and `¬ HeatKernelEquiv Φ₁ Φ₂`), provided `Φ₁ > 0`
   at some point `t_i / i` (in fact whenever `∀ t ≥ 1, 0 < Φ₁ t`, or directly if `Φ₁` is positive). -/
theorem thm_sup (Fam : SupSurfaceFamily) :
    ∃ (M : Fam.Surface) (g₁ g₂ : Fam.Metric) (C : ℝ),
      0 < C ∧
      Fam.isConnectedCompleteBoundedGeom M g₁ ∧
      Fam.isConnectedCompleteBoundedGeom M g₂ ∧
      Fam.comparableMetrics M g₁ g₂ C ∧
      (∀ t, 0 < t → 0 < Fam.supHeatKernel M g₁ t) ∧
      (∀ s t, 0 < s → s ≤ t → Fam.supHeatKernel M g₁ t ≤ Fam.supHeatKernel M g₁ s) ∧
      (∀ i : ℕ, 1 ≤ i → ∃ t : ℝ, (i : ℝ) ≤ t ∧
        (i : ℝ) * Fam.supHeatKernel M g₁ (t / (i : ℝ)) ≤ Fam.supHeatKernel M g₂ t) := by
  classical
  obtain ⟨C₀, V, F, E, NE, G, w₁, w₂, s, hC₀, hconn, _, hw₁, hw₂,
    hs, hfast, hslow, hsmall⟩ := prop_graphs
  letI : ∀ n, Fintype (V n) := F
  letI : ∀ n, DecidableEq (V n) := E
  letI : ∀ n, Nonempty (V n) := NE
  have hw₁' (n : ℕ) (e : (G n).Edge) : 0 ≤ w₁ n e := by
    rcases hw₁ n e with h | h <;> rw [h] <;> norm_num
  have hw₂' (n : ℕ) (e : (G n).Edge) : 0 ≤ w₂ n e := by
    rcases hw₂ n e with h | h <;> rw [h] <;> norm_num
  have step (i : ℕ) :
      ∃ (n : ℕ) (u v : V n), 1 ≤ i →
        Finset.univ.sup' Finset.univ_nonempty
          (fun y => killedHeatKernel (G n) (w₁ n) v (s n / (i : ℝ)) y y) ≤
            C₀ / (Fintype.card (V n) : ℝ) ∧
        8 * C₀ * (i : ℝ) / (Fintype.card (V n) : ℝ) ≤
          killedHeatKernel (G n) (w₂ n) v (s n) u u := by
    let j := max i 1
    have hj : 1 ≤ j := le_max_right _ _
    have hlarge := hslow.eventually
      (eventually_ge_atTop (16 * C₀ * (j : ℝ)))
    have hhalf := hsmall.eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    obtain ⟨n, h₁, h₂, h₃⟩ :=
      ((hfast j hj).and (hlarge.and hhalf)).exists
    change 16 * C₀ * (j : ℝ) ≤
      (Fintype.card (V n) : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty
          (fun u => graphHeatKernel (G n) (w₂ n) (s n) u u) at h₂
    change s n / (Fintype.card (V n) : ℝ) < 1 / 2 at h₃
    obtain ⟨u, hu⟩ := finite_max_attained
      (fun u => graphHeatKernel (G n) (w₂ n) (s n) u u)
    rw [hu] at h₂
    obtain ⟨v, hv⟩ :=
      (lem_kill (G n) (w₂ n) (hw₂' n) u (s n) (hs n)).2
    refine ⟨n, u, v, ?_⟩
    intro hi
    have hji : j = i := max_eq_left hi
    rw [hji] at h₁ h₂
    have hi' : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hip : (0 : ℝ) < (i : ℝ) := lt_of_lt_of_le zero_lt_one hi'
    have hN : (0 : ℝ) < (Fintype.card (V n) : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (V n))
    constructor
    · apply Finset.sup'_le
      intro y _
      have hk := (lem_kill (G n) (w₁ n) (hw₁' n) u
        (s n / (i : ℝ)) (div_pos (hs n) hip)).1
      exact (hk v y y).trans (h₁ y (s n / (i : ℝ)) le_rfl)
    · have hlow : 16 * C₀ * (i : ℝ) / (Fintype.card (V n) : ℝ) ≤
          graphHeatKernel (G n) (w₂ n) (s n) u u := by
        apply (div_le_iff₀ hN).mpr
        rw [mul_comm (graphHeatKernel (G n) (w₂ n) (s n) u u)
          (Fintype.card (V n) : ℝ)]
        exact h₂
      calc
        8 * C₀ * (i : ℝ) / (Fintype.card (V n) : ℝ) =
            (1 / 2 : ℝ) *
              (16 * C₀ * (i : ℝ) / (Fintype.card (V n) : ℝ)) := by ring
        _ ≤ (1 - s n / (Fintype.card (V n) : ℝ)) *
            graphHeatKernel (G n) (w₂ n) (s n) u u := by
          exact mul_le_mul (by linarith only [h₃]) hlow
            (by positivity) (by linarith only [h₃])
        _ ≤ killedHeatKernel (G n) (w₂ n) v (s n) u u := hv
  choose n u v hstep using step
  obtain ⟨M, g₁, g₂, C, a, p₁U, p₂U,
    hC, hg₁, hg₂, hcomp, hpos, hanti, hjoin⟩ :=
    @SupSurfaceFamily.joinFromGraphs Fam
      (fun i => V (n i))
      (fun i => F (n i))
      (fun i => E (n i))
      (fun i => NE (n i))
      (fun i => G (n i))
      (fun i => hconn (n i))
      (fun i => w₁ (n i))
      (fun i => w₂ (n i))
      (fun i e => hw₁ (n i) e)
      (fun i e => hw₂ (n i) e)
      u v (fun i => s (n i)) (fun i => hs (n i)) C₀ hC₀
  refine ⟨M, g₁, g₂, C, hC, hg₁, hg₂, hcomp, hpos, hanti, ?_⟩
  intro i hi
  obtain ⟨ha, ht, ⟨hp₁, hp₂⟩, hd, hf₁, hf₂⟩ := hjoin i hi
  obtain ⟨hq₁, hq₂⟩ := hstep i hi
  have hi' : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hN : (0 : ℝ) < (Fintype.card (V (n i)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (V (n i)))
  refine ⟨a i * s (n i) / Fam.κ, ht, ?_⟩
  exact localization_ratio hC₀ hN hi' ha hq₁ hq₂ hp₁ hp₂ hd hf₁ hf₂

/-- Corollary from §1 (L84–86): if `Φ₁` is antitone and strictly positive on `(0, ∞)` and
`∀ i ≥ 1, ∃ t ≥ i, i * Φ₁(t / i) ≤ Φ₂(t)`, then `¬ HeatKernelEquivLarge Φ₁ Φ₂` (and hence
`¬ HeatKernelEquiv Φ₁ Φ₂`). -/
theorem not_heatKernelEquivLarge_of_sup_ratio (Φ₁ Φ₂ : ℝ → ℝ)
    (hpos : ∀ t, 0 < t → 0 < Φ₁ t)
    (hanti : ∀ s t, 0 < s → s ≤ t → Φ₁ t ≤ Φ₁ s)
    (hratio : ∀ i : ℕ, 1 ≤ i → ∃ t : ℝ, (i : ℝ) ≤ t ∧ (i : ℝ) * Φ₁ (t / (i : ℝ)) ≤ Φ₂ t) :
    ¬ HeatKernelEquivLarge Φ₁ Φ₂ ∧ ¬ HeatKernelEquiv Φ₁ Φ₂ := by
  have hlarge : ¬ HeatKernelEquivLarge Φ₁ Φ₂ := by
    rintro ⟨c, C, T₀, hc, _, hC, hbounds⟩
    obtain ⟨i, hi⟩ := exists_nat_gt (max (max C (1 / c)) T₀)
    have hiC : C < (i : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hi
    have hic : 1 / c < (i : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hi
    have hiT : T₀ < (i : ℝ) := lt_of_le_of_lt (le_max_right _ _) hi
    have hi₁ : (1 : ℝ) ≤ (i : ℝ) := hC.trans hiC.le
    have hi₁' : 1 ≤ i := by exact_mod_cast hi₁
    have hip : (0 : ℝ) < (i : ℝ) := lt_of_lt_of_le zero_lt_one hi₁
    obtain ⟨t, ht, hrat⟩ := hratio i hi₁'
    have htp : 0 < t := hip.trans_le ht
    have hti : 0 < t / (i : ℝ) := div_pos htp hip
    have hct : t / (i : ℝ) ≤ c * t := by
      apply (div_le_iff₀ hip).mpr
      have hci : 1 ≤ (i : ℝ) * c := (div_le_iff₀ hc).mp hic.le
      calc
        t = t * 1 := (mul_one t).symm
        _ ≤ t * ((i : ℝ) * c) := mul_le_mul_of_nonneg_left hci htp.le
        _ = c * t * (i : ℝ) := by ring
    have hupper := (hbounds t (hiT.le.trans ht)).2
    have hle : (i : ℝ) * Φ₁ (t / (i : ℝ)) ≤ C * Φ₁ (t / (i : ℝ)) := by
      exact hrat.trans (hupper.trans
        (mul_le_mul_of_nonneg_left (hanti _ _ hti hct) (zero_le_one.trans hC)))
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hiC (hpos _ hti))) hle
  refine ⟨hlarge, ?_⟩
  rintro ⟨c, C, hc, hc₁, hC, hbounds⟩
  exact hlarge ⟨c, C, 1, hc, hc₁, hC, hbounds⟩

end HeatKernelQI

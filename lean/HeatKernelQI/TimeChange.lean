-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatKernelQI.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic

/-!
# Time-Change Comparison (§7), SRW Spectral Inequalities (§7), and 1D Poincaré Core (§2.2)

Proves unconditionally from Lean's three standard axioms:
- **Lemma 7.2** (`lem:tc`): return-probability comparison under a random Lipschitz time change
  `Z_s = Ž_{B(s)}` with `B(0) = 0` and `c ≤ B' ≤ C`.
- **§7 SRW Remark** (`srw_spectral_comparison`): pointwise spectral comparison inequalities
  `ξ^{2n} ≤ exp(-2n(1 - |ξ|))` and `exp(-4n(1 - ξ)) ≤ ξ^{2n} + exp(-2n)` for `|ξ| ≤ 1`.
- **Lemma 2.1 (1D analytic core)** (`lem_poin_radial`): Hardy–Poincaré inequality on the hyperbolic
  funnel `[3, ∞)` with weight `e^s` and Poincaré inequality on a trap cylinder `[0, ℓ]`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace HeatKernelQI

private lemma tc_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b := by
  rw [← uIcc_of_le hab] at hf
  exact hf.intervalIntegrable

private lemma tc_measurableSet {α : Type*} [MeasurableSpace α] {P : α → Prop}
    (hP : Measurable P) : MeasurableSet {x | P x} := by
  simpa [Set.preimage] using hP (measurableSet_singleton True)

private lemma tc_expand_bilip {f : ℝ → ℝ} {T : Set ℝ} {c : ℝ}
    (hc : 0 < c)
    (hT0 : T ⊆ Ici (0 : ℝ))
    (hlo : ∀ a b, 0 ≤ a → a ≤ b → c * (b - a) ≤ f b - f a) :
    ENNReal.ofReal c * volume T ≤ volume (f '' T) := by
  rw [(f '' T).measure_eq_iInf_isOpen volume]
  refine le_iInf fun U => le_iInf fun hTU => le_iInf fun hU => ?_
  let Cs : Set (Set ℝ) := connectedComponentIn U '' U
  have hCs_open : ∀ C ∈ Cs, IsOpen C := by
    rintro _ ⟨x, _, rfl⟩
    exact hU.connectedComponentIn
  have hCs_pre : ∀ C ∈ Cs, IsPreconnected C := by
    rintro _ ⟨x, _, rfl⟩
    exact isPreconnected_connectedComponentIn
  have hCs_ne : ∀ C ∈ Cs, C.Nonempty := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hCs_disj : Cs.PairwiseDisjoint id := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro z hzx hzy
    exact hne ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)
  have hCs_cnt : Cs.Countable := hCs_disj.countable_of_isOpen hCs_open hCs_ne
  have hU_eq : (⋃ C ∈ Cs, C) = U := by
    ext y
    constructor
    · rintro ⟨_, ⟨C, rfl⟩, ⟨_, ⟨hC, rfl⟩, hy⟩⟩
      rcases hC with ⟨x, _, rfl⟩
      exact connectedComponentIn_subset U x hy
    · intro hy
      exact Set.mem_biUnion ⟨y, hy, rfl⟩ (mem_connectedComponentIn hy)
  have hcomp_bound : ∀ C ∈ Cs, ENNReal.ofReal c * volume (f ⁻¹' C ∩ Ici (0 : ℝ)) ≤ volume C := by
    intro C hC
    by_cases htop : volume C = ⊤
    · rw [htop]; exact le_top
    have hne : C.Nonempty := hCs_ne C hC
    have hpre : IsPreconnected C := hCs_pre C hC
    have hbdd_above : BddAbove C := by
      by_contra hnot
      rw [not_bddAbove_iff] at hnot
      rcases hne with ⟨y₀, hy₀⟩
      have hIoi : Ioi y₀ ⊆ C := by
        intro z hz
        rcases hnot z with ⟨y₁, hy₁, hzy₁⟩
        exact hpre.ordConnected.out hy₀ hy₁ ⟨hz.le, hzy₁.le⟩
      have hvol : volume (Ioi y₀) ≤ volume C := measure_mono hIoi
      rw [Real.volume_Ioi] at hvol
      exact htop (top_unique hvol)
    have hbdd_below : BddBelow C := by
      by_contra hnot
      rw [not_bddBelow_iff] at hnot
      rcases hne with ⟨y₀, hy₀⟩
      have hIio : Iio y₀ ⊆ C := by
        intro z hz
        rcases hnot z with ⟨y₁, hy₁, hy₁z⟩
        exact hpre.ordConnected.out hy₁ hy₀ ⟨hy₁z.le, hz.le⟩
      have hvol : volume (Iio y₀) ≤ volume C := measure_mono hIio
      rw [Real.volume_Iio] at hvol
      exact htop (top_unique hvol)
    set a := sInf C
    set b := sSup C
    have hC_sub : C ⊆ Icc a b :=
      fun y hy => ⟨csInf_le hbdd_below hy, le_csSup hbdd_above hy⟩
    have hIoo_sub : Ioo a b ⊆ C := by
      intro z hz
      rcases (lt_csSup_iff hbdd_above hne).mp hz.2 with ⟨y₂, hy₂, hzy₂⟩
      rcases (csInf_lt_iff hbdd_below hne).mp hz.1 with ⟨y₁, hy₁, hy₁z⟩
      exact hpre.ordConnected.out hy₁ hy₂ ⟨hy₁z.le, hzy₂.le⟩
    have hvolC : ENNReal.ofReal (b - a) ≤ volume C := by
      rw [← Real.volume_Ioo]
      exact measure_mono hIoo_sub
    set E : Set ℝ := f ⁻¹' C ∩ Ici (0 : ℝ)
    rcases E.eq_empty_or_nonempty with hE | ⟨x₀, hx₀⟩
    · simp [hE]
    have hdiff : ∀ x ∈ E, ∀ y ∈ E, y - x ≤ (b - a) / c := by
      intro x hx y hy
      rcases le_total y x with hle | hle
      · have hba : 0 ≤ b - a := by
          have hfx := hC_sub hx.1
          linarith [hfx.1, hfx.2]
        exact (sub_nonpos.mpr hle).trans (div_nonneg hba hc.le)
      · have hfx := hC_sub hx.1
        have hfy := hC_sub hy.1
        have hstep : c * (y - x) ≤ f y - f x := hlo x y hx.2 hle
        rw [le_div_iff₀ hc]
        linarith [hfx.1, hfy.2]
    have hE_below : BddBelow E := ⟨0, fun x hx => hx.2⟩
    have hE_above : BddAbove E :=
      ⟨x₀ + (b - a) / c, fun y hy => by linarith [hdiff x₀ hx₀ y hy]⟩
    have hE_sub : E ⊆ Icc (sInf E) (sSup E) :=
      fun x hx => ⟨csInf_le hE_below hx, le_csSup hE_above hx⟩
    have hE_len : sSup E - sInf E ≤ (b - a) / c := by
      have h1 : ∀ x ∈ E, sSup E ≤ x + (b - a) / c := fun x hx =>
        csSup_le ⟨x₀, hx₀⟩ fun y hy => by linarith [hdiff x hx y hy]
      have h2 : sSup E - (b - a) / c ≤ sInf E :=
        le_csInf ⟨x₀, hx₀⟩ fun x hx => by linarith [h1 x hx]
      linarith
    calc
      ENNReal.ofReal c * volume E
          ≤ ENNReal.ofReal c * volume (Icc (sInf E) (sSup E)) :=
            mul_le_mul_of_nonneg_left (measure_mono hE_sub) (by positivity)
      _ = ENNReal.ofReal c * ENNReal.ofReal (sSup E - sInf E) := by
            rw [Real.volume_Icc]
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal ((b - a) / c) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hE_len) (by positivity)
      _ = ENNReal.ofReal (c * ((b - a) / c)) := by
            rw [← ENNReal.ofReal_mul hc.le]
      _ = ENNReal.ofReal (b - a) := by
            rw [mul_div_cancel₀ _ hc.ne']
      _ ≤ volume C := hvolC
  have hT_sub : T ⊆ ⋃ C ∈ Cs, (f ⁻¹' C ∩ Ici (0 : ℝ)) := by
    intro x hx
    have hfx : f x ∈ U := hTU ⟨x, hx, rfl⟩
    rw [← hU_eq] at hfx
    rcases Set.mem_iUnion₂.mp hfx with ⟨C, hC, hfxC⟩
    exact Set.mem_biUnion hC ⟨hfxC, hT0 hx⟩
  calc
    ENNReal.ofReal c * volume T
        ≤ ENNReal.ofReal c * volume (⋃ C ∈ Cs, (f ⁻¹' C ∩ Ici (0 : ℝ))) :=
          mul_le_mul_of_nonneg_left (measure_mono hT_sub) (by positivity)
    _ ≤ ENNReal.ofReal c * ∑' C : Cs, volume (f ⁻¹' C.1 ∩ Ici (0 : ℝ)) := by
          gcongr
          haveI : Countable Cs := hCs_cnt.to_subtype
          rw [Set.biUnion_eq_iUnion]
          exact measure_iUnion_le _
    _ = ∑' C : Cs, ENNReal.ofReal c * volume (f ⁻¹' C.1 ∩ Ici (0 : ℝ)) := by
          rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' C : Cs, volume C.1 :=
          tsum_le_tsum fun C => hcomp_bound C.1 C.2
    _ = volume (⋃ C ∈ Cs, C) := by
          haveI : Countable Cs := hCs_cnt.to_subtype
          rw [Set.biUnion_eq_iUnion, measure_iUnion]
          · intro C₁ C₂ hne
            exact hCs_disj C₁.2 C₂.2 (Subtype.coe_ne_coe.mpr hne)
          · intro C
            exact (hCs_open C.1 C.2).measurableSet
    _ = volume U := by rw [hU_eq]

private lemma tc_window {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : ℝ → Ω → Prop)
    (hP : Measurable (fun p : ℝ × Ω => P p.1 p.2))
    (hanti : ∀ s t, 0 < s → s ≤ t → μ.real {ω | P t ω} ≤ μ.real {ω | P s ω})
    (a b : ℝ) (ha : 0 < a) :
    μ {ω | P b ω} * volume (Ioc a b) ≤
        (∫⁻ ω, volume ({t | P t ω} ∩ Ioc a b) ∂μ) ∧
      (∫⁻ ω, volume ({t | P t ω} ∩ Ioc a b) ∂μ) ≤
        μ {ω | P a ω} * volume (Ioc a b) := by
  let E : Set (ℝ × Ω) := {p | P p.1 p.2}
  have hE : MeasurableSet E := tc_measurableSet hP
  have hsec (ω : Ω) : MeasurableSet {t | P t ω} := by
    exact hE.preimage (show Measurable (fun t : ℝ => (t, ω)) by fun_prop)
  have hfub :
      (∫⁻ t in Ioc a b, μ {ω | P t ω}) =
        ∫⁻ ω, volume ({t | P t ω} ∩ Ioc a b) ∂μ := by
    calc
      _ = ((volume.restrict (Ioc a b)).prod μ) E :=
        (Measure.prod_apply hE).symm
      _ = ∫⁻ ω, (volume.restrict (Ioc a b)) {t | P t ω} ∂μ :=
        Measure.prod_apply_symm hE
      _ = _ := by
        apply lintegral_congr_ae
        exact Filter.Eventually.of_forall fun ω => Measure.restrict_apply (hsec ω)
  have hanti' (r t : ℝ) (hr : 0 < r) (hrt : r ≤ t) :
      μ {ω | P t ω} ≤ μ {ω | P r ω} := by
    exact (ENNReal.toReal_le_toReal
      (measure_ne_top μ {ω | P t ω})
      (measure_ne_top μ {ω | P r ω})).mp (hanti r t hr hrt)
  rw [← hfub]
  constructor
  · calc
      _ = ∫⁻ _t in Ioc a b, μ {ω | P b ω} := by
        simp [lintegral_const]
      _ ≤ ∫⁻ t in Ioc a b, μ {ω | P t ω} := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hanti' t b (ha.trans ht.1) ht.2
  · calc
      _ ≤ ∫⁻ _t in Ioc a b, μ {ω | P a ω} := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hanti' a t ha ht.1.le
      _ = _ := by simp [lintegral_const]

/-- **Lemma 7.2 (`lem:tc`):** Let `Z, Ž` be processes on a probability space `(Ω, μ)` with
`Z r ω = Ž (B ω r) ω`, where `B ω` is increasing and bi-Lipschitz on `[0, ∞)` with `B ω 0 = 0`
and `c * (b - a) ≤ B ω b - B ω a ≤ C * (b - a)` for all `0 ≤ a ≤ b` (`0 < c ≤ C`, equivalent to
increasing absolutely continuous `B` with `c ≤ B' ≤ C` a.e., including piecewise-linear Markov
time changes). Taking joint measurability and nonincreasing return probabilities (`hZ_anti`,
`hZc_anti`) as explicit hypotheses, for every `s > 0` we have
`μ.real {ω | Z s ω = u} ≤ (2 * C / c) * μ.real {ω | Ž (c * s / 2) ω = u}`. -/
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
    μ.real {ω | Z s ω = u} ≤ (2 * C / c) * μ.real {ω | Zcheck (c * s / 2) ω = u} := by
  have hs2 : 0 < s / 2 := by positivity
  have hcs : 0 < c * s / 2 := by positivity
  have hC0 : 0 < C := hc.trans_le hC
  have hends : c * s / 2 ≤ C * s := by
    linarith only [mul_le_mul_of_nonneg_right hC hs.le, mul_pos hc hs]
  have hpath (ω : Ω) :
      ENNReal.ofReal c * volume ({r | Z r ω = u} ∩ Ioc (s / 2) s) ≤
        volume ({r | Zcheck r ω = u} ∩ Ioc (c * s / 2) (C * s)) := by
    let T : Set ℝ := {r | Z r ω = u} ∩ Ioc (s / 2) s
    have hT0 : T ⊆ Ici (0 : ℝ) := by
      intro r hr
      exact (hs2.trans hr.2.1).le
    have hexpand : ENNReal.ofReal c * volume T ≤ volume (B ω '' T) :=
      tc_expand_bilip hc hT0 (fun a b ha hab => (hB_lip ω a b ha hab).1)
    refine hexpand.trans (measure_mono ?_)
    rintro _ ⟨r, hr, rfl⟩
    have hr0 : 0 ≤ r := hT0 hr
    have hrlo : s / 2 < r := hr.2.1
    have hrhi : r ≤ s := hr.2.2
    have hb := hB_lip ω 0 r le_rfl hr0
    simp only [hB0, sub_zero] at hb
    refine ⟨(hrel r ω hr0).symm.trans hr.1, ?_, ?_⟩
    · linarith only [hb.1, mul_lt_mul_of_pos_left hrlo hc]
    · exact hb.2.trans (mul_le_mul_of_nonneg_left hrhi hC0.le)
  have hlo := (tc_window μ (fun r ω => Z r ω = u)
    hZ_meas hZ_anti (s / 2) s hs2).1
  have hhi := (tc_window μ (fun r ω => Zcheck r ω = u)
    hZc_meas hZc_anti (c * s / 2) (C * s) hcs).2
  have hcmp :
      ENNReal.ofReal c * (μ {ω | Z s ω = u} * volume (Ioc (s / 2) s)) ≤
        μ {ω | Zcheck (c * s / 2) ω = u} * volume (Ioc (c * s / 2) (C * s)) := by
    calc
      _ ≤ ENNReal.ofReal c *
          (∫⁻ ω, volume ({r | Z r ω = u} ∩ Ioc (s / 2) s) ∂μ) :=
        mul_le_mul_of_nonneg_left hlo (by positivity)
      _ = ∫⁻ ω, ENNReal.ofReal c *
          volume ({r | Z r ω = u} ∩ Ioc (s / 2) s) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ ω, volume ({r | Zcheck r ω = u} ∩ Ioc (c * s / 2) (C * s)) ∂μ :=
        lintegral_mono hpath
      _ ≤ _ := hhi
  have hfin :
      μ {ω | Zcheck (c * s / 2) ω = u} * volume (Ioc (c * s / 2) (C * s)) ≠ ⊤ := by
    apply ENNReal.mul_ne_top (measure_ne_top _ _)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hfin hcmp
  have hlen : 0 ≤ s - s / 2 := by linarith
  simp only [Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal hlen, ENNReal.toReal_ofReal (sub_nonneg.mpr hends)] at hreal
  change c * (μ.real {ω | Z s ω = u} * (s - s / 2)) ≤
    μ.real {ω | Zcheck (c * s / 2) ω = u} * (C * s - c * s / 2) at hreal
  apply (mul_le_mul_iff_of_pos_left (mul_pos hc hs2)).mp
  calc
    _ = c * (μ.real {ω | Z s ω = u} * (s - s / 2)) := by ring
    _ ≤ μ.real {ω | Zcheck (c * s / 2) ω = u} * (C * s - c * s / 2) := hreal
    _ ≤ μ.real {ω | Zcheck (c * s / 2) ω = u} * (C * s) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hcs.le) measureReal_nonneg
    _ = _ := by field_simp <;> ring

/-- **§7 Simple Random Walk Spectral Comparison (L538–541):**
For every `ξ ∈ [-1, 1]` and every `n : ℕ`:
1. `ξ ^ (2 * n) ≤ exp (-2 * n * (1 - |ξ|))`.
2. `exp (-4 * n * (1 - ξ)) ≤ ξ ^ (2 * n) + exp (-2 * n)`. -/
theorem srw_spectral_comparison (ξ : ℝ) (hξ : |ξ| ≤ 1) (n : ℕ) :
    ξ ^ (2 * n) ≤ Real.exp (-(2 * (n : ℝ)) * (1 - |ξ|)) ∧
    Real.exp (-(4 * (n : ℝ)) * (1 - ξ)) ≤ ξ ^ (2 * n) + Real.exp (-(2 * (n : ℝ))) := by
  have hx : ξ ≤ 1 := (le_abs_self ξ).trans hξ
  have hn : 0 ≤ (n : ℝ) := by positivity
  constructor
  · have he : |ξ| ≤ Real.exp (|ξ| - 1) := by
      linarith only [Real.add_one_le_exp (|ξ| - 1)]
    calc
      ξ ^ (2 * n) = |ξ| ^ (2 * n) := by
        rw [pow_mul, pow_mul, sq_abs]
      _ ≤ (Real.exp (|ξ| - 1)) ^ (2 * n) :=
        pow_le_pow_left₀ (abs_nonneg _) he _
      _ = Real.exp (-(2 * (n : ℝ)) * (1 - |ξ|)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  · by_cases h : 1 / 2 ≤ ξ
    · have hx0 : 0 ≤ ξ := by linarith
      have he : Real.exp (-(2 * (1 - ξ))) ≤ ξ := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
        calc
          1 ≤ ξ * (2 * (1 - ξ) + 1) := by
            nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx)]
          _ ≤ ξ * Real.exp (2 * (1 - ξ)) :=
            mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hx0
      calc
        Real.exp (-(4 * (n : ℝ)) * (1 - ξ)) =
            (Real.exp (-(2 * (1 - ξ)))) ^ (2 * n) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        _ ≤ ξ ^ (2 * n) :=
          pow_le_pow_left₀ (Real.exp_pos _).le he _
        _ ≤ _ := le_add_of_nonneg_right (Real.exp_pos _).le
    · have hx' : ξ < 1 / 2 := lt_of_not_ge h
      have hp : 0 ≤ ξ ^ (2 * n) := by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg _) _
      calc
        Real.exp (-(4 * (n : ℝ)) * (1 - ξ)) ≤ Real.exp (-(2 * (n : ℝ))) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_nonneg hn (sub_nonneg.mpr hx'.le)]
        _ ≤ _ := le_add_of_nonneg_left hp

private lemma tc_integral_sq_le {v : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hv : IntervalIntegrable v volume 0 s)
    (hv2 : IntervalIntegrable (fun t => (v t) ^ 2) volume 0 s) :
    (∫ t in (0 : ℝ)..s, v t) ^ 2 ≤
      s * (∫ t in (0 : ℝ)..s, (v t) ^ 2) := by
  rcases hs.eq_or_lt with h | h
  · subst s
    simp
  let m := ∫ t in (0 : ℝ)..s, v t
  have hineq :
      (∫ t in (0 : ℝ)..s, (2 * s * m) * v t) ≤
        ∫ t in (0 : ℝ)..s, (m ^ 2 + s ^ 2 * (v t) ^ 2) := by
    apply intervalIntegral.integral_mono_on h.le (hv.const_mul _)
      (intervalIntegrable_const.add (hv2.const_mul _))
    intro t _
    nlinarith only [sq_nonneg (m - s * v t)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hv2.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul] at hineq
  apply (mul_le_mul_iff_of_pos_left h).mp
  dsimp only [m] at hineq
  linarith only [hineq]

private lemma tc_funnel (u u' : ℝ → ℝ) (R : ℝ) (hR : 3 ≤ R)
    (hu : ∀ s ∈ Icc 3 R, HasDerivAt u (u' s) s)
    (hu' : ContinuousOn u' (Icc 3 R)) (hzero : u R = 0) :
    (∫ s in (3 : ℝ)..R, (u s) ^ 2 * Real.exp s) ≤
        4 * (∫ s in (3 : ℝ)..R, (u' s) ^ 2 * Real.exp s) ∧
      (u 3) ^ 2 * Real.exp 3 ≤
        4 * (∫ s in (3 : ℝ)..R, (u' s) ^ 2 * Real.exp s) := by
  let A := fun s : ℝ => (u s) ^ 2 * Real.exp s
  let J := fun s : ℝ => (u' s) ^ 2 * Real.exp s
  let D := fun s : ℝ => 2 * u s * u' s * Real.exp s + (u s) ^ 2 * Real.exp s
  have huc : ContinuousOn u (Icc 3 R) := by
    intro x hx
    exact (hu x hx).continuousAt.continuousWithinAt
  have he : ContinuousOn Real.exp (Icc 3 R) := Real.continuous_exp.continuousOn
  have hAc : ContinuousOn A (Icc 3 R) := (huc.pow 2).mul he
  have hJc : ContinuousOn J (Icc 3 R) := (hu'.pow 2).mul he
  have hDc : ContinuousOn D (Icc 3 R) := by
    exact (((continuousOn_const.mul huc).mul hu').mul he).add hAc
  have hAi := tc_intervalIntegrable hR hAc
  have hJi := tc_intervalIntegrable hR hJc
  have hDi := tc_intervalIntegrable hR hDc
  have hder : ∀ x ∈ uIcc 3 R, HasDerivAt A (D x) x := by
    intro x hx
    rw [uIcc_of_le hR] at hx
    have hd : HasDerivAt A _ x :=
      ((hu x hx).pow 2).mul (Real.hasDerivAt_exp x)
    simp [D, mul_assoc, mul_comm, mul_left_comm, add_comm] at hd ⊢
    exact hd
  have hftc : (∫ t in (3 : ℝ)..R, D t) = 0 - (u 3) ^ 2 * Real.exp 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hDi]
    simp [A, hzero]
  have hcomp :
      (∫ t in (3 : ℝ)..R, A t) ≤
        ∫ t in (3 : ℝ)..R, (2 * D t + 4 * J t) := by
    apply intervalIntegral.integral_mono_on hR hAi
      ((hDi.const_mul 2).add (hJi.const_mul 4))
    intro t _
    dsimp only [A, D, J]
    linarith only [mul_nonneg (sq_nonneg (u t + 2 * u' t)) (Real.exp_pos t).le]
  rw [intervalIntegral.integral_add (hDi.const_mul 2) (hJi.const_mul 4),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hftc] at hcomp
  have hA0 : 0 ≤ ∫ t in (3 : ℝ)..R, A t := by
    apply intervalIntegral.integral_nonneg hR
    intro t _
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hb : 0 ≤ (u 3) ^ 2 * Real.exp 3 :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  change (∫ t in (3 : ℝ)..R, A t) ≤ 4 * (∫ t in (3 : ℝ)..R, J t) ∧
    (u 3) ^ 2 * Real.exp 3 ≤ 4 * (∫ t in (3 : ℝ)..R, J t)
  constructor <;> linarith only [hcomp, hA0, hb]

private lemma tc_trap (u u' : ℝ → ℝ) (ℓ : ℝ) (hℓ : 1 ≤ ℓ)
    (hu : ∀ s ∈ Icc 0 ℓ, HasDerivAt u (u' s) s)
    (hu' : ContinuousOn u' (Icc 0 ℓ)) :
    (∫ s in (0 : ℝ)..ℓ, (u s) ^ 2) ≤
      2 * ℓ * (u 0) ^ 2 + ℓ ^ 2 * (∫ s in (0 : ℝ)..ℓ, (u' s) ^ 2) := by
  have hℓ0 : 0 ≤ ℓ := by linarith
  have huc : ContinuousOn u (Icc 0 ℓ) := by
    intro x hx
    exact (hu x hx).continuousAt.continuousWithinAt
  have hv2 : ContinuousOn (fun t => (u' t) ^ 2) (Icc 0 ℓ) := hu'.pow 2
  let J := ∫ t in (0 : ℝ)..ℓ, (u' t) ^ 2
  have hdiff (s : ℝ) (hs : s ∈ Icc 0 ℓ) :
      (u s - u 0) ^ 2 ≤ s * J := by
    have hsub : Icc 0 s ⊆ Icc 0 ℓ := by
      intro t ht
      exact ⟨ht.1, ht.2.trans hs.2⟩
    have hsub' : Icc s ℓ ⊆ Icc 0 ℓ := by
      intro t ht
      exact ⟨hs.1.trans ht.1, ht.2⟩
    have hi := tc_intervalIntegrable hs.1 (hu'.mono hsub)
    have hi2 := tc_intervalIntegrable hs.1 (hv2.mono hsub)
    have hi2' := tc_intervalIntegrable hs.2 (hv2.mono hsub')
    have hftc : (∫ t in (0 : ℝ)..s, u' t) = u s - u 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
      intro t ht
      rw [uIcc_of_le hs.1] at ht
      exact hu t (hsub ht)
    have hmono : (∫ t in (0 : ℝ)..s, (u' t) ^ 2) ≤ J := by
      unfold J
      rw [← intervalIntegral.integral_add_adjacent_intervals hi2 hi2']
      apply le_add_of_nonneg_right
      apply intervalIntegral.integral_nonneg hs.2
      intro t _
      exact sq_nonneg _
    rw [← hftc]
    exact (tc_integral_sq_le hs.1 hi hi2).trans
      (mul_le_mul_of_nonneg_left hmono hs.1)
  let F := fun x : ℝ => x * (2 * (u 0) ^ 2) + x ^ 2 * J
  let G := fun x : ℝ => 2 * (u 0) ^ 2 + 2 * x * J
  have hF (x : ℝ) : HasDerivAt F (G x) x := by
    have hd : HasDerivAt F _ x :=
      ((hasDerivAt_id' x).mul_const (2 * (u 0) ^ 2)).add
        (((hasDerivAt_id' x).pow 2).mul_const J)
    simp [G, mul_assoc] at hd ⊢
    exact hd
  have hGc : Continuous G := by
    unfold G
    fun_prop
  have hGi : IntervalIntegrable G volume 0 ℓ := hGc.intervalIntegrable _ _
  have hUi : IntervalIntegrable (fun s => (u s) ^ 2) volume 0 ℓ :=
    tc_intervalIntegrable hℓ0 (huc.pow 2)
  calc
    (∫ s in (0 : ℝ)..ℓ, (u s) ^ 2) ≤ ∫ s in (0 : ℝ)..ℓ, G s := by
      apply intervalIntegral.integral_mono_on hℓ0 hUi hGi
      intro s hs
      change (u s) ^ 2 ≤ 2 * (u 0) ^ 2 + 2 * s * J
      nlinarith only [hdiff s hs, sq_nonneg (u s - 2 * u 0)]
    _ = F ℓ - F 0 := by
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hGi
    _ = 2 * ℓ * (u 0) ^ 2 + ℓ ^ 2 * (∫ s in (0 : ℝ)..ℓ, (u' s) ^ 2) := by
      dsimp only [F, J]
      ring

/-- **Lemma 2.1 (`lem:poin`) — 1D Funnel & Trap Poincaré Core:**
1. *Hyperbolic funnel end `[3, R]` (`R ≥ 3`)* with area weight `e^s`: for any `C¹` function `u`
   with `u R = 0`,
   `(∫ s in 3..R, (u s)^2 * exp s) + (u 3)^2 * exp 3 ≤ 4 * ∫ s in 3..R, (u' s)^2 * exp s`.
2. *Trap cylinder `[0, ℓ]` (`ℓ ≥ 1`)*: for any `C¹` function `u` on `[0, ℓ]`,
   `∫ s in 0..ℓ, (u s)^2 ≤ 2 * ℓ * (u 0)^2 + ℓ^2 * ∫ s in 0..ℓ, (u' s)^2`. -/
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
        2 * ℓ * (u 0) ^ 2 + ℓ ^ 2 * (∫ s in (0 : ℝ)..ℓ, (u' s) ^ 2)) := by
  exact ⟨tc_funnel, tc_trap⟩

end HeatKernelQI

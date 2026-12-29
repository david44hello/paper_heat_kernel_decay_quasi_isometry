-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatKernelQI.Defs
public import HeatKernelQI.PointwiseHitting

/-!
# Pointwise Decay Exponent and Theorem 1.1 (§2.4 & §3: `prop:decay`, `thm:point`)
-/

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace HeatKernelQI

private lemma eventually_log_linear (K c B : ℝ) (hK : 0 ≤ K) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, K * Real.log x + B < c * x := by
  let d := c / (K + 1)
  have hK' : 0 < K + 1 := by linarith
  have hd : 0 < d := div_pos hc hK'
  have he : (K + 1) * d = c := by
    dsimp only [d]
    field_simp
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop ((B - K * Real.log d) / d)] with x hx hx'
  have hh := (div_lt_iff₀ hd).mp hx'
  have hl := Real.log_le_sub_one_of_pos (mul_pos hd hx)
  rw [Real.log_mul hd.ne' hx.ne'] at hl
  rw [← he]
  nlinarith only [hh, mul_le_mul_of_nonneg_left hl hK, hK]

private lemma eventually_quad (B K c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, K * x + B ≤ c * x ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((K + |B|) / c)] with x hx hx'
  have hx0 : 0 ≤ x := by linarith
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hx') hx0
  have h' := mul_le_mul_of_nonneg_left hx (abs_nonneg B)
  nlinarith only [h, h', le_abs_self B]

private lemma sqrt_scale_atTop (d : ℝ) (hd : 0 < d) :
    Tendsto (fun x : ℝ => Real.sqrt (x / d)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b ^ 2 * d)] with x hx
  have h : b ^ 2 ≤ x / d := (le_div_iff₀ hd).mpr hx
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs] at h'
  exact (le_abs_self b).trans h'

private lemma log_sqrt_aux {x : ℝ} (hx : 0 < x) :
    Real.log (Real.sqrt x) = Real.log x / 2 := by
  have h := congrArg Real.log (Real.sq_sqrt hx.le)
  rw [Real.log_pow] at h
  push_cast at h
  linarith

set_option maxHeartbeats 800000 in
private lemma lower_index {Λ A C u : ℝ}
    (hΛ : 1 < Λ) (hA : 0 < A) (hC : 0 < C)
    (hu : A < u * (2 * Real.log Λ)) :
    ∀ᶠ t : ℝ in atTop, ∃ i : ℕ, 2 ≤ i ∧ t ≤ (Λ ^ (i * i)) ^ 2 ∧
      A * (i : ℝ) ^ 2 + C * (i : ℝ) ≤ u * Real.log t := by
  let d := 2 * Real.log Λ
  have hlog := Real.log_pos hΛ
  have hd : 0 < d := by dsimp only [d]; positivity
  have hΛ0 : 0 < Λ := by linarith
  have hpoly := eventually_quad (9 * A + 3 * C) (6 * A + C)
    (u * d - A) (sub_pos.mpr hu)
  have hsTop := (sqrt_scale_atTop d hd).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hsTop.eventually hpoly] with t ht hp
  let s := Real.sqrt (Real.log t / d)
  change (6 * A + C) * s + (9 * A + 3 * C) ≤ (u * d - A) * s ^ 2 at hp
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have he : s ^ 2 * d = Real.log t := by
    dsimp only [s]
    rw [Real.sq_sqrt (div_nonneg (Real.log_pos ht).le hd.le),
      div_mul_cancel₀ _ hd.ne']
  let i := ⌈s⌉₊ + 2
  have hi : (i : ℝ) = (⌈s⌉₊ : ℝ) + 2 := by simp [i]
  have hl : s ≤ (i : ℝ) := by
    rw [hi]
    linarith [Nat.le_ceil s]
  have hr : (i : ℝ) ≤ s + 3 := by
    rw [hi]
    linarith [Nat.ceil_lt_add_one hs]
  refine ⟨i, by dsimp only [i]; omega, ?_, ?_⟩
  · have ht0 : 0 < t := by linarith
    have hpow : 0 < (Λ ^ (i * i)) ^ 2 := by positivity
    apply (Real.log_le_log_iff ht0 hpow).mp
    rw [Real.log_pow, Real.log_pow]
    push_cast
    have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hl 2) hd.le
    rw [he] at hm
    dsimp only [d] at hm
    nlinarith only [hm]
  · calc
      A * (i : ℝ) ^ 2 + C * (i : ℝ) ≤ A * (s + 3) ^ 2 + C * (s + 3) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg i) hr 2) hA.le)
          (mul_le_mul_of_nonneg_left hr hC.le)
      _ ≤ u * Real.log t := by
        rw [← he]
        nlinarith only [hp]

set_option maxHeartbeats 1200000 in
private lemma decay_lower {θ Λ : ℝ} (D : PointwiseDecaySystem θ Λ)
    {A C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hrate : ∀ k : ℕ, 2 ≤ k →
      Real.exp (-A * (k : ℝ) - C * Real.sqrt (k : ℝ)) ≤ D.hit.fCirc 1 k ∧
      Real.exp (-A * (k : ℝ) - C * Real.sqrt (k : ℝ)) ≤ D.hit.fCirc k 1)
    (a : ℝ) (ha : a < -(3 / 2 : ℝ) - A / Real.log Λ) :
    ∀ᶠ t : ℝ in atTop, a < Real.log (D.q t) / Real.log t := by
  have hΛ := Real.log_pos D.hΛ
  have hratio : 0 < A / Real.log Λ := div_pos hA hΛ
  let u := (-(3 / 2 : ℝ) - a + A / Real.log Λ) / 4
  have hu0 : 0 < u := by
    dsimp only [u]
    linarith
  have hu1 : A < u * (2 * Real.log Λ) := by
    have h : A / Real.log Λ < 2 * u := by
      dsimp only [u]
      linarith
    linarith only [(div_lt_iff₀ hΛ).mp h]
  have hu2 : 0 < -(3 / 2 : ℝ) - 2 * u - a := by
    dsimp only [u]
    linarith
  have hc := D.hc_lo
  have hCl := D.hC_lo
  have hc2 : 0 < D.c_lo / 2 := by positivity
  let B := Real.log D.c_lo + 2 * Real.log (D.c_lo / 2)
  have herror := eventually_log_linear u D.c_exp_lo
    (Real.log D.C_lo - Real.log (D.c_lo / 2)) hu0.le D.hc_exp_lo
  have hslack := Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop ((-B) / (-(3 / 2 : ℝ) - 2 * u - a)))
  filter_upwards [eventually_ge_atTop D.T_lo, eventually_gt_atTop (1 : ℝ),
    lower_index D.hΛ hA hC hu1, herror, hslack] with t ht ht1 hi he hs
  obtain ⟨i, hi2, hit, hip⟩ := hi
  have ht0 : 0 < t := by linarith
  have hlt := Real.log_pos ht1
  let w := D.c_lo / 2 * Real.exp (-(u * Real.log t))
  have hw : 0 < w := mul_pos hc2 (Real.exp_pos _)
  have hbad : D.C_lo * Real.exp (-D.c_exp_lo * t) ≤ w := by
    apply (Real.log_le_log_iff (mul_pos hCl (Real.exp_pos _)) hw).mp
    dsimp only [w]
    rw [Real.log_mul hCl.ne' (Real.exp_pos _).ne',
      Real.log_mul hc2.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    linarith only [he]
  have hk : 2 ≤ i * i :=
    (by norm_num : 2 ≤ 2 * 2).trans (Nat.mul_le_mul hi2 hi2)
  obtain ⟨hf, hb⟩ := hrate (i * i) hk
  have hsmall : Real.exp (-(u * Real.log t)) ≤
      Real.exp (-A * ((i * i : ℕ) : ℝ) - C * Real.sqrt ((i * i : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg i)]
    nlinarith only [hip]
  have hstep (y : ℝ) (hy : Real.exp (-(u * Real.log t)) ≤ y) :
      w ≤ D.c_lo * y - D.C_lo * Real.exp (-D.c_exp_lo * t) := by
    have h := mul_le_mul_of_nonneg_left hy hc.le
    dsimp only [w] at hbad ⊢
    linarith only [h, hbad]
  have hf' := hstep _ (hsmall.trans hf)
  have hb' := hstep _ (hsmall.trans hb)
  let P := D.c_lo * t⁻¹ * (t ^ (-(1 : ℝ) / 2))
  have hP : 0 < P := by dsimp only [P]; positivity
  have hmain : P * w * w ≤ D.q t := by
    refine le_trans ?_ (D.q_lower_step t ht i hi2 hit
      (hw.le.trans hf') (hw.le.trans hb'))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf' hP.le) hb' hw.le
      (mul_nonneg hP.le (hw.le.trans hf'))
  have hlogP : Real.log P = Real.log D.c_lo - (3 / 2 : ℝ) * Real.log t := by
    have hpi : 0 < D.c_lo * t⁻¹ := by positivity
    have hpr : 0 < t ^ (-(1 : ℝ) / 2) := by positivity
    dsimp only [P]
    rw [Real.log_mul hpi.ne' hpr.ne', Real.log_mul hc.ne' (inv_pos.mpr ht0).ne',
      Real.log_inv, Real.log_rpow ht0]
    ring
  have hlogw : Real.log w = Real.log (D.c_lo / 2) - u * Real.log t := by
    dsimp only [w]
    rw [Real.log_mul hc2.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hq := Real.log_le_log (mul_pos (mul_pos hP hw) hw) hmain
  rw [Real.log_mul (mul_pos hP hw).ne' hw.ne',
    Real.log_mul hP.ne' hw.ne', hlogP, hlogw] at hq
  have hsl := (div_lt_iff₀ hu2).mp hs
  dsimp only [B] at hsl
  apply (lt_div_iff₀ hlt).mpr
  nlinarith only [hsl, hq]

set_option maxHeartbeats 1200000 in
private lemma decay_series {θ Λ : ℝ} (D : PointwiseDecaySystem θ Λ)
    {A C v : ℝ} (hv : 0 < v) (hgap : v * Real.log Λ < A)
    (hrate : ∀ k : ℕ, 2 ≤ k →
      D.hit.F 1 k ≤ Real.exp (-A * (k : ℝ) + C * Real.sqrt (k : ℝ)) ∧
      D.hit.F k 1 ≤ Real.exp (-A * (k : ℝ) + C * Real.sqrt (k : ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 < L →
      (∑' i : ℕ, if 2 ≤ i ∧ L < Λ ^ (i * i)
        then D.hit.F 1 (i * i) * D.hit.F (i * i) 1 else 0) ≤
          K * Real.exp (-2 * v * Real.log L) := by
  let d := A - v * Real.log Λ
  have hd : 0 < d := sub_pos.mpr hgap
  let B := (2 * C + 1) ^ 2 / (4 * d)
  have h4d : 0 < 4 * d := by positivity
  have he : B * (4 * d) = (2 * C + 1) ^ 2 :=
    div_mul_cancel₀ _ h4d.ne'
  have hquad (x : ℝ) : (2 * C + 1) * x ≤ d * x ^ 2 + B := by
    apply le_of_mul_le_mul_right _ h4d
    nlinarith only [sq_nonneg (2 * d * x - (2 * C + 1)), he]
  let r := Real.exp (-1)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [Real.exp_lt_one_iff]
    norm_num
  have hs : Summable (fun i : ℕ => r ^ i) :=
    summable_geometric_of_lt_one hr0.le hr1
  let S := ∑' i : ℕ, r ^ i
  refine ⟨Real.exp B * (|S| + 1), by positivity, ?_⟩
  intro L hL
  let T := Real.exp (B + -2 * v * Real.log L)
  have hT : 0 < T := Real.exp_pos _
  let f : ℕ → ℝ := fun i =>
    if 2 ≤ i ∧ L < Λ ^ (i * i)
    then D.hit.F 1 (i * i) * D.hit.F (i * i) 1 else 0
  have hf : ∀ i, 0 ≤ f i := by
    intro i
    dsimp only [f]
    split_ifs
    · exact mul_nonneg (D.hit.F_nonneg _ _) (D.hit.F_nonneg _ _)
    · exact le_rfl
  have hbound : ∀ i : ℕ, f i ≤ T * r ^ i := by
    intro i
    dsimp only [f]
    split_ifs with hi
    · have hk : 2 ≤ i * i :=
        (by norm_num : 2 ≤ 2 * 2).trans (Nat.mul_le_mul hi.1 hi.1)
      obtain ⟨hf1, hf2⟩ := hrate (i * i) hk
      have hl := Real.log_le_log hL hi.2.le
      rw [Real.log_pow, Nat.cast_mul] at hl
      have hg := mul_le_mul_of_nonneg_left hl hv.le
      have hq := hquad (i : ℝ)
      have hn := mul_nonneg hd.le (sq_nonneg (i : ℝ))
      dsimp only [d] at hq hn
      refine (mul_le_mul hf1 hf2 (D.hit.F_nonneg _ _) (Real.exp_pos _).le).trans ?_
      dsimp only [T, r]
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg i)]
      nlinarith only [hq, hg, hn]
    · exact mul_nonneg hT.le (pow_nonneg hr0.le i)
  have hsum : HasSum (fun i : ℕ => T * r ^ i) (T * S) :=
    hs.hasSum.mul_left T
  have hfs : Summable f := Summable.of_nonneg_of_le hf hbound hsum.summable
  change (∑' i : ℕ, f i) ≤ _
  calc
    (∑' i : ℕ, f i) ≤ ∑' i : ℕ, T * r ^ i :=
      hfs.tsum_le_tsum hbound hsum.summable
    _ = T * S := hsum.tsum_eq
    _ ≤ T * (|S| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self S]) hT.le
    _ = Real.exp B * (|S| + 1) * Real.exp (-2 * v * Real.log L) := by
      dsimp only [T]
      rw [Real.exp_add]
      ring

private lemma decay_first_term {C c t w : ℝ}
    (hC : 0 < C) (ht : 0 < t) (hr : 1 ≤ Real.log t)
    (hp : (1 + w) * Real.log t + Real.log C ≤ c * (Real.log t) ^ 2) :
    C * (Real.sqrt t / Real.log t) ^ 2 *
      Real.exp (-c * t / (Real.sqrt t / Real.log t) ^ 2) ≤
        Real.exp (-(w * Real.log t)) := by
  have hl : 0 < Real.log t := by linarith
  have hL2 : (Real.sqrt t / Real.log t) ^ 2 = t / (Real.log t) ^ 2 := by
    rw [div_pow, Real.sq_sqrt ht.le]
  rw [hL2]
  have he : -c * t / (t / (Real.log t) ^ 2) = -c * (Real.log t) ^ 2 := by
    field_simp
    <;> ring
  rw [he]
  have hsq : 0 < (Real.log t) ^ 2 := by positivity
  have hd := div_pos ht hsq
  have hm := mul_pos hC hd
  apply (Real.log_le_log_iff (mul_pos hm (Real.exp_pos _)) (Real.exp_pos _)).mp
  rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_mul hC.ne' hd.ne',
    Real.log_div ht.ne' hsq.ne', Real.log_pow, Real.log_exp, Real.log_exp]
  push_cast
  nlinarith only [hp, Real.log_nonneg hr]

private lemma decay_second_term {δ w r : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : 1 ≤ r)
    (hp : w * r + 0 ≤ -Real.log (1 - δ) * r ^ 2) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ 3 * r ^ 2 ∧
      (1 - δ) ^ n ≤ Real.exp (-(w * r)) := by
  let n := ⌈r ^ 2⌉₊ + 1
  have hn : (n : ℝ) = (⌈r ^ 2⌉₊ : ℝ) + 1 := by simp [n]
  have hn1 : r ^ 2 ≤ (n : ℝ) := by
    rw [hn]
    linarith [Nat.le_ceil (r ^ 2)]
  have hn2 : (n : ℝ) ≤ 3 * r ^ 2 := by
    rw [hn]
    nlinarith [Nat.ceil_lt_add_one (sq_nonneg r)]
  have hd : 0 < 1 - δ := sub_pos.mpr hδ1
  have hlog : Real.log (1 - δ) < 0 :=
    Real.log_neg hd (by linarith)
  refine ⟨n, by dsimp only [n]; omega, hn2, ?_⟩
  apply (Real.log_le_log_iff (pow_pos hd n) (Real.exp_pos _)).mp
  rw [Real.log_pow, Real.log_exp]
  have h := mul_le_mul_of_nonneg_left hn1 (neg_nonneg.mpr hlog.le)
  nlinarith only [h, hp]

set_option maxHeartbeats 800000 in
private lemma decay_third_term {C K t v : ℝ} {n : ℕ}
    (hC : 0 < C) (hK : 0 < K) (ht : 0 < t) (hl : 0 < Real.log t)
    (hn : 1 ≤ n) (hn' : (n : ℝ) ≤ 3 * (Real.log t) ^ 2) :
    C * Real.sqrt (4 * (n : ℝ) / t) *
      (K * Real.exp (-2 * v * Real.log (Real.sqrt t / Real.log t))) ≤
    Real.exp ((Real.log C + Real.log K + Real.log 12 / 2) +
      (1 + 2 * v) * Real.log (Real.log t) - (1 / 2 + v) * Real.log t) := by
  have hn0 : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have h4n : 0 < 4 * (n : ℝ) := by positivity
  have hnt := div_pos h4n ht
  have hs := Real.sqrt_pos.2 hnt
  have hst := Real.sqrt_pos.2 ht
  have hsqr : 0 < (Real.log t) ^ 2 := by positivity
  have hlogn := Real.log_le_log h4n
    (show 4 * (n : ℝ) ≤ 12 * (Real.log t) ^ 2 by linarith only [hn'])
  rw [Real.log_mul (by norm_num : (12 : ℝ) ≠ 0) hsqr.ne', Real.log_pow] at hlogn
  push_cast at hlogn
  have hL : Real.log (Real.sqrt t / Real.log t) =
      Real.log t / 2 - Real.log (Real.log t) := by
    rw [Real.log_div hst.ne' hl.ne', log_sqrt_aux ht]
  have hc := mul_pos hC hs
  have hk : 0 < K * Real.exp (-2 * v * Real.log (Real.sqrt t / Real.log t)) :=
    mul_pos hK (Real.exp_pos _)
  apply (Real.log_le_log_iff (mul_pos hc hk) (Real.exp_pos _)).mp
  rw [Real.log_mul hc.ne' hk.ne', Real.log_mul hC.ne' hs.ne',
    Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
    log_sqrt_aux hnt, Real.log_div h4n.ne' ht.ne', hL]
  nlinarith only [hlogn]

set_option maxHeartbeats 1600000 in
private lemma decay_upper {θ Λ : ℝ} (D : PointwiseDecaySystem θ Λ)
    {A C : ℝ} (hA : 0 < A)
    (hrate : ∀ k : ℕ, 2 ≤ k →
      D.hit.F 1 k ≤ Real.exp (-A * (k : ℝ) + C * Real.sqrt (k : ℝ)) ∧
      D.hit.F k 1 ≤ Real.exp (-A * (k : ℝ) + C * Real.sqrt (k : ℝ)))
    (b : ℝ) (hb : -(3 / 2 : ℝ) - A / Real.log Λ < b) :
    ∀ᶠ t : ℝ in atTop, Real.log (D.q t) / Real.log t < b := by
  have hΛ := Real.log_pos D.hΛ
  have hratio := div_pos hA hΛ
  have hm : max 0 (-(3 / 2 : ℝ) - b) < A / Real.log Λ :=
    max_lt hratio (by linarith)
  obtain ⟨v, hvlo, hvhi⟩ := exists_between hm
  have hv : 0 < v := lt_of_le_of_lt (le_max_left _ _) hvlo
  have hv' : -(3 / 2 : ℝ) - b < v := lt_of_le_of_lt (le_max_right _ _) hvlo
  have hgap : v * Real.log Λ < A := (lt_div_iff₀ hΛ).mp hvhi
  obtain ⟨K, hK, hseries⟩ := decay_series D hv hgap hrate
  let w := (1 / 2 : ℝ) + v
  let H := 1 + 2 * v
  let B := max 0 (Real.log D.C_up + Real.log K + Real.log 12 / 2)
  have hB : 0 ≤ B := le_max_left _ _
  have hB' : Real.log D.C_up + Real.log K + Real.log 12 / 2 ≤ B :=
    le_max_right _ _
  have hH : 0 < H := by dsimp only [H]; linarith
  have hmargin : 0 < b + 1 + w := by
    dsimp only [w]
    linarith only [hv']
  have hδ : 0 < -Real.log (1 - D.δ) := by
    exact neg_pos.mpr (Real.log_neg (sub_pos.mpr D.hδ_lt)
      (sub_lt_self _ D.hδ_pos))
  have hC := D.hC_up
  have hfirst := eventually_quad (Real.log D.C_up) (1 + w) D.c_up D.hc_up
  have hsecond := eventually_quad 0 w (-Real.log (1 - D.δ)) hδ
  have hlast := eventually_log_linear H (b + 1 + w)
    (Real.log D.C_up + Real.log 3 + B) hH.le hmargin
  filter_upwards [eventually_ge_atTop D.T_up, eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    Real.tendsto_log_atTop.eventually hfirst,
    Real.tendsto_log_atTop.eventually hsecond,
    Real.tendsto_log_atTop.eventually hlast] with t ht ht0 hr hp1 hp2 hp3
  have hl : 0 < Real.log t := by linarith
  have hll := Real.log_nonneg hr
  obtain ⟨n, hn, hn', hnexp⟩ := decay_second_term D.hδ_pos D.hδ_lt hr hp2
  let L := Real.sqrt t / Real.log t
  have hL : 0 < L := div_pos (Real.sqrt_pos.2 ht0) hl
  let W := Real.exp (B + H * Real.log (Real.log t) - w * Real.log t)
  have hW : 0 < W := Real.exp_pos _
  have hsmall : Real.exp (-(w * Real.log t)) ≤ W := by
    apply Real.exp_le_exp.mpr
    linarith only [hB, mul_nonneg hH.le hll]
  have h1 : D.C_up * L ^ 2 * Real.exp (-D.c_up * t / L ^ 2) ≤ W :=
    (decay_first_term hC ht0 hr hp1).trans hsmall
  have h2 : (1 - D.δ) ^ n ≤ W := hnexp.trans hsmall
  have h3a := decay_third_term (v := v) hC hK ht0 hl hn hn'
  have h3b :
      Real.exp ((Real.log D.C_up + Real.log K + Real.log 12 / 2) +
        (1 + 2 * v) * Real.log (Real.log t) - (1 / 2 + v) * Real.log t) ≤ W := by
    apply Real.exp_le_exp.mpr
    dsimp only [H, w]
    linarith only [hB']
  have hfac : 0 ≤ D.C_up * Real.sqrt (4 * (n : ℝ) / t) :=
    mul_nonneg hC.le (Real.sqrt_nonneg _)
  have h3 :
      D.C_up * Real.sqrt (4 * (n : ℝ) / t) *
        (∑' i : ℕ, if 2 ≤ i ∧ L < Λ ^ (i * i)
          then D.hit.F 1 (i * i) * D.hit.F (i * i) 1 else 0) ≤ W :=
    (mul_le_mul_of_nonneg_left (hseries L hL) hfac).trans (h3a.trans h3b)
  have hCt := div_pos hC ht0
  have hq : D.q t ≤ D.C_up / t * (3 * W) := by
    refine le_trans (D.q_upper_split t ht n hn) ?_
    apply mul_le_mul_of_nonneg_left _ hCt.le
    refine (add_le_add (add_le_add h1 h2) h3).trans ?_
    exact le_of_eq (by ring)
  have hlogq := Real.log_le_log (D.q_pos t ht0) hq
  have h3W : 0 < 3 * W := by positivity
  have hlogW : Real.log W = B + H * Real.log (Real.log t) - w * Real.log t :=
    Real.log_exp _
  rw [Real.log_mul hCt.ne' h3W.ne', Real.log_div hC.ne' ht0.ne',
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hW.ne', hlogW] at hlogq
  apply (div_lt_iff₀ hl).mpr
  nlinarith only [hlogq, hp3]

private lemma rescaled_log_limit (q : ℝ → ℝ)
    (hpos : ∀ t, 0 < t → 0 < q t) {E : ℝ}
    (hq : Tendsto (fun t : ℝ => Real.log (q t) / Real.log t) atTop (𝓝 E))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ => Real.log (a * q (b * t)) / Real.log t)
      atTop (𝓝 E) := by
  have ht : Tendsto (fun t : ℝ => b * t) atTop atTop := by
    refine tendsto_atTop.2 fun y => ?_
    filter_upwards [eventually_ge_atTop (y / b)] with t h
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp h
  have hz (c : ℝ) : Tendsto (fun t : ℝ => c / Real.log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hsum : Tendsto (fun t : ℝ =>
      Real.log a / Real.log t +
        Real.log (q (b * t)) / Real.log (b * t) *
          (Real.log b / Real.log t + 1)) atTop (𝓝 (0 + E * (0 + 1))) :=
    (hz (Real.log a)).add ((hq.comp ht).mul
      ((hz (Real.log b)).add tendsto_const_nhds))
  simp only [zero_add, mul_one] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    ht.eventually (eventually_gt_atTop (1 : ℝ))] with t ht1 hbt
  have ht0 : 0 < t := by linarith
  have hbt0 := mul_pos hb ht0
  have hlt := Real.log_pos ht1
  have hlbt : 0 < Real.log (b * t) := Real.log_pos hbt
  have hratio : Real.log b / Real.log t + 1 =
      Real.log (b * t) / Real.log t := by
    rw [Real.log_mul hb.ne' ht0.ne', add_div, div_self hlt.ne']
  rw [Real.log_mul ha.ne' (hpos _ hbt0).ne', hratio,
    ← mul_div_assoc, div_mul_cancel₀ _ hlbt.ne', add_div]

private lemma harnack_log_limit {θ Λ : ℝ} (D : PointwiseDecaySystem θ Λ)
    (x : D.Point) {E : ℝ}
    (hq : Tendsto (fun t : ℝ => Real.log (D.q t) / Real.log t) atTop (𝓝 E)) :
    Tendsto (fun t : ℝ => Real.log (D.p t x) / Real.log t) atTop (𝓝 E) := by
  obtain ⟨C, T, hC, _, hh⟩ := D.harnack x
  have hlo := rescaled_log_limit D.q D.q_pos hq C⁻¹ 2
    (inv_pos.mpr hC) (by norm_num)
  have hhi := rescaled_log_limit D.q D.q_pos hq C (1 / 2)
    hC (by norm_num)
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [(tendsto_order.1 hlo).1 a ha,
      eventually_ge_atTop T, eventually_ge_atTop C,
      eventually_gt_atTop (1 : ℝ)] with t hat ht htc ht1
    have ht0 : 0 < t := by linarith
    have hq' := D.q_antitone (t + C) (2 * t) (by linarith) (by linarith)
    have hcmp := (mul_le_mul_of_nonneg_left hq' (inv_pos.mpr hC).le).trans
      (hh t ht).1
    have hp := mul_pos (inv_pos.mpr hC) (D.q_pos (2 * t) (by linarith))
    exact hat.trans_le
      (div_le_div_of_nonneg_right (Real.log_le_log hp hcmp) (Real.log_pos ht1).le)
  · intro b hb
    filter_upwards [(tendsto_order.1 hhi).2 b hb,
      eventually_ge_atTop T, eventually_ge_atTop (2 * C),
      eventually_gt_atTop (1 : ℝ)] with t hbt ht htc ht1
    have ht0 : 0 < t := by linarith
    have hq' := D.q_antitone (1 / 2 * t) (t - C) (by linarith) (by linarith)
    have hcmp := (hh t ht).2.trans (mul_le_mul_of_nonneg_left hq' hC.le)
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right
        (Real.log_le_log (D.p_pos t x ht0) hcmp) (Real.log_pos ht1).le) hbt

/-- **Proposition 2.6 (`prop:decay`):** For every `x` in `M_θ`,
`log p(t, x, x) / log t → -3/2 - A / log Λ` as `t → ∞`, where `A = (1 - θ) A₁ + θ A₂`. -/
theorem prop_decay {θ Λ : ℝ} (D : PointwiseDecaySystem θ Λ) (x : D.Point) :
    let A₁ := homDecayRate (D.hit.Fhom false)
    let A₂ := homDecayRate (D.hit.Fhom true)
    let A := (1 - θ) * A₁ + θ * A₂
    Filter.Tendsto (fun t : ℝ => Real.log (D.p t x) / Real.log t)
      Filter.atTop (𝓝 (-(3 / 2 : ℝ) - A / Real.log Λ)) := by
  let A₁ := homDecayRate (D.hit.Fhom false)
  let A₂ := homDecayRate (D.hit.Fhom true)
  let A := (1 - θ) * A₁ + θ * A₂
  have hA₁ : 0 < A₁ := ((lem_block D.hit).1 false).1
  have hA₂ : 0 < A₂ := ((lem_block D.hit).1 true).1
  have hA : 0 < A := by
    rcases D.hθ0.eq_or_lt with h | h
    · dsimp only [A]
      rw [← h, sub_zero, one_mul, zero_mul, add_zero]
      exact hA₁
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr D.hθ1) hA₁.le) (mul_pos h hA₂)
  obtain ⟨C, hC, hr⟩ := lem_rate D.hθ0 D.hθ1 D.hit
  have hq : Tendsto (fun t : ℝ => Real.log (D.q t) / Real.log t)
      atTop (𝓝 (-(3 / 2 : ℝ) - A / Real.log Λ)) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact decay_lower D hA hC
        (fun k hk => ⟨(hr k hk).1, (hr k hk).2.2.1⟩) a ha
    · intro b hb
      exact decay_upper D (C := C) hA
        (fun k hk => ⟨(hr k hk).2.1, (hr k hk).2.2.2⟩) b hb
  exact harnack_log_limit D x hq

private lemma mixing_parameter {x y z : ℝ} (hx : x ≤ z) (hy : z ≤ y) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) * x + θ * y = z := by
  rcases (hx.trans hy).eq_or_lt with h | h
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    linarith
  · have hd := sub_pos.mpr h
    refine ⟨(z - x) / (y - x), div_nonneg (sub_nonneg.mpr hx) hd.le,
      (div_le_iff₀ hd).mpr (by linarith), ?_⟩
    field_simp
    <;> ring

/-- **Theorem 1.1 (`thm:point`):** For any `a, b > 3/2` and any `PointwiseSurfaceFamily`, there exist
a connected complete bounded-geometry surface `M` with two comparable metrics `g₁, g₂`
(`C⁻¹ g₁ ≤ g₂ ≤ C g₁`) and point type `X` whose diagonal heat kernels `p₁, p₂` satisfy
`log p₁(t, x, x) / log t → -a` and `log p₂(t, x, x) / log t → -b` as `t → ∞` for every `x : X`. -/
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
        Filter.atTop (𝓝 (-b))) := by
  obtain ⟨hA₂, hsmall⟩ := lem_small Fam
  let R := max a b - 3 / 2
  have hR : 0 < R := sub_pos.mpr (lt_of_lt_of_le ha (le_max_left _ _))
  let Λ := Real.exp (homDecayRate Fam.Fhom2 / R)
  have hΛ : 1 < Λ := by
    exact Real.one_lt_exp_iff.mpr (div_pos hA₂ hR)
  have hlog := Real.log_pos hΛ
  have htop : (max a b - 3 / 2) * Real.log Λ = homDecayRate Fam.Fhom2 := by
    change R * Real.log (Real.exp (homDecayRate Fam.Fhom2 / R)) =
      homDecayRate Fam.Fhom2
    rw [Real.log_exp]
    field_simp
  have hmin : 0 < min a b - 3 / 2 := sub_pos.mpr (lt_min ha hb)
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp hsmall)
    ((min a b - 3 / 2) * Real.log Λ) (mul_pos hmin hlog)
  let ℓ := max L₀ 1
  have hℓ : 0 < ℓ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hℓrate : homDecayRate (Fam.Fhom1 ℓ) ≤ (min a b - 3 / 2) * Real.log Λ := by
    have hd := hL₀ ℓ (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  have hchoose (r : ℝ) (hr0 : min a b ≤ r) (hr1 : r ≤ max a b) :
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
        (1 - θ) * homDecayRate (Fam.Fhom1 ℓ) +
          θ * homDecayRate Fam.Fhom2 = (r - 3 / 2) * Real.log Λ := by
    apply mixing_parameter
    · exact hℓrate.trans
        (mul_le_mul_of_nonneg_right (sub_le_sub hr0 le_rfl) hlog.le)
    · exact (mul_le_mul_of_nonneg_right (sub_le_sub hr1 le_rfl) hlog.le).trans htop.le
  obtain ⟨θ₁, h01, h11, he1⟩ := hchoose a (min_le_left _ _) (le_max_left _ _)
  obtain ⟨θ₂, h02, h12, he2⟩ := hchoose b (min_le_right _ _) (le_max_right _ _)
  have hdec (r θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
      (he : (1 - θ) * homDecayRate (Fam.Fhom1 ℓ) +
        θ * homDecayRate Fam.Fhom2 = (r - 3 / 2) * Real.log Λ)
      (x : Fam.surfacePoint (Fam.carrier ℓ Λ hℓ hΛ)) :
      Tendsto (fun t : ℝ => Real.log
        (Fam.diagHeatKernel (Fam.carrier ℓ Λ hℓ hΛ)
          (Fam.metricOf ℓ Λ θ hℓ hΛ h0 h1) t x) / Real.log t)
        atTop (𝓝 (-r)) := by
    let D := Fam.decaySystem ℓ Λ θ hℓ hΛ h0 h1
    have e₁ : D.hit.Fhom false = Fam.Fhom1 ℓ := by
      funext n
      exact (Fam.hom1_eq ℓ Λ θ hℓ hΛ h0 h1 n).1
    have e₂ : D.hit.Fhom true = Fam.Fhom2 := by
      funext n
      exact (Fam.hom2_eq ℓ Λ θ hℓ hΛ h0 h1 n).1
    have e : -(3 / 2 : ℝ) -
        ((1 - θ) * homDecayRate (D.hit.Fhom false) +
          θ * homDecayRate (D.hit.Fhom true)) / Real.log Λ = -r := by
      rw [e₁, e₂, he]
      field_simp
      <;> ring
    have hfun : (fun t : ℝ => Real.log
        (Fam.diagHeatKernel (Fam.carrier ℓ Λ hℓ hΛ)
          (Fam.metricOf ℓ Λ θ hℓ hΛ h0 h1) t x) / Real.log t) =
        (fun t : ℝ => Real.log
          (D.p t ((Fam.pointEquiv ℓ Λ θ hℓ hΛ h0 h1).symm x)) / Real.log t) := by
      funext t
      rw [Fam.diagHeatKernel_eq]
    rw [hfun, ← e]
    exact prop_decay D ((Fam.pointEquiv ℓ Λ θ hℓ hΛ h0 h1).symm x)
  obtain ⟨C, hC, hcomp⟩ :=
    Fam.metrics_comp ℓ Λ θ₁ θ₂ hℓ hΛ h01 h11 h02 h12
  exact ⟨Fam.carrier ℓ Λ hℓ hΛ,
    Fam.metricOf ℓ Λ θ₁ hℓ hΛ h01 h11,
    Fam.metricOf ℓ Λ θ₂ hℓ hΛ h02 h12,
    C, hC, Fam.surfacePoint_nonempty (Fam.carrier ℓ Λ hℓ hΛ),
    Fam.geom_ok ℓ Λ θ₁ hℓ hΛ h01 h11,
    Fam.geom_ok ℓ Λ θ₂ hℓ hΛ h02 h12,
    hcomp, hdec a θ₁ h01 h11 he1, hdec b θ₂ h02 h12 he2⟩

end HeatKernelQI

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatKernelQI.Defs
public import HeatKernelQI.FiniteMarkov
public import HeatKernelQI.PointwiseHitting
public import HeatKernelQI.PointwiseDecay
public import HeatKernelQI.SupSurface
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace HeatKernelQI.Witnesses

noncomputable section

theorem exists_hittingSymmetryData : Nonempty HittingSymmetryData := by
  exact ⟨{
    F := fun j k => (1 / 2 : ℝ) ^ (j + k)
    G_1k := fun k => (1 / 2 : ℝ) ^ (1 + k)
    G_k1 := fun k => (1 / 2 : ℝ) ^ (1 + k)
    C_G := 1
    hCG_pos := zero_lt_one
    green_symm := fun _ _ => rfl
    G_1k_lo := fun _ _ => by simp
    G_1k_hi := fun _ _ => by simp
    G_k1_lo := fun _ _ => by simp [Nat.add_comm]
    G_k1_hi := fun _ _ => by simp [Nat.add_comm]
  }⟩

private def stepProb (ℓ : ℝ) (b : Bool) : ℝ :=
  if b then Real.exp (-1) else Real.exp (-1 / (ℓ + 1))

private def stepClass (θ : ℝ) (m : ℕ) : Bool :=
  decide (pieceKind θ m ≠ .P1)

private def margin (ℓ : ℝ) : ℝ :=
  min (stepProb ℓ true) (1 - stepProb ℓ false)

private def pathProb (ℓ θ : ℝ) (j k : ℕ) : ℝ :=
  ∏ m ∈ Finset.Ico (min j k) (max j k), stepProb ℓ (stepClass θ m)

private lemma stepProb_pos (ℓ : ℝ) (b : Bool) :
    0 < stepProb ℓ b := by
  unfold stepProb
  split <;> exact Real.exp_pos _

private lemma stepProb_order (ℓ : ℝ) (hℓ : 0 < ℓ) :
    stepProb ℓ true ≤ stepProb ℓ false ∧ stepProb ℓ false < 1 := by
  change Real.exp (-1) ≤ Real.exp (-1 / (ℓ + 1)) ∧
    Real.exp (-1 / (ℓ + 1)) < 1
  constructor
  · apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity : 0 < ℓ + 1)).mpr
    linarith
  · rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

private lemma margin_pos (ℓ : ℝ) (hℓ : 0 < ℓ) :
    0 < margin ℓ := by
  exact lt_min (stepProb_pos ℓ true)
    (sub_pos.mpr (stepProb_order ℓ hℓ).2)

private lemma margin_lt (ℓ : ℝ) (hℓ : 0 < ℓ) :
    margin ℓ < 1 := by
  have h := stepProb_order ℓ hℓ
  exact lt_of_le_of_lt (min_le_left _ _) (h.1.trans_lt h.2)

private lemma stepProb_bounds (ℓ : ℝ) (hℓ : 0 < ℓ) (b : Bool) :
    margin ℓ ≤ stepProb ℓ b ∧ stepProb ℓ b ≤ 1 - margin ℓ := by
  have ho := (stepProb_order ℓ hℓ).1
  have hl : stepProb ℓ true ≤ stepProb ℓ b := by
    cases b
    · exact ho
    · exact le_rfl
  have hu : stepProb ℓ b ≤ stepProb ℓ false := by
    cases b
    · exact le_rfl
    · exact ho
  constructor
  · exact (min_le_left _ _).trans hl
  · have hm : margin ℓ ≤ 1 - stepProb ℓ false := min_le_right _ _
    linarith

private lemma pathProb_pos (ℓ θ : ℝ) (j k : ℕ) :
    0 < pathProb ℓ θ j k := by
  unfold pathProb
  exact Finset.prod_pos (fun _ _ => stepProb_pos _ _)

private lemma pathProb_symm (ℓ θ : ℝ) (j k : ℕ) :
    pathProb ℓ θ j k = pathProb ℓ θ k j := by
  unfold pathProb
  rw [min_comm j k, max_comm j k]

private lemma pathProb_mul (ℓ θ : ℝ) (j k l : ℕ)
    (hjk : j ≤ k) (hkl : k ≤ l) :
    pathProb ℓ θ j l = pathProb ℓ θ j k * pathProb ℓ θ k l := by
  have hjl := hjk.trans hkl
  unfold pathProb
  rw [min_eq_left hjl, max_eq_right hjl,
    min_eq_left hjk, max_eq_right hjk,
    min_eq_left hkl, max_eq_right hkl]
  have hd : Disjoint (Finset.Ico j k) (Finset.Ico k l) := by
    apply Finset.disjoint_left.mpr
    intro m hm hn
    have hm' := Finset.mem_Ico.mp hm
    have hn' := Finset.mem_Ico.mp hn
    omega
  have hu : Finset.Ico j l = Finset.Ico j k ∪ Finset.Ico k l := by
    ext m
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hu, Finset.prod_union hd]

private lemma pathProb_mul_rev (ℓ θ : ℝ) (j k l : ℕ)
    (hjk : j ≤ k) (hkl : k ≤ l) :
    pathProb ℓ θ l j = pathProb ℓ θ l k * pathProb ℓ θ k j := by
  rw [pathProb_symm ℓ θ l j, pathProb_symm ℓ θ l k,
    pathProb_symm ℓ θ k j, pathProb_mul ℓ θ j k l hjk hkl, mul_comm]

private lemma pathProb_flat (ℓ θ : ℝ) (b : Bool) (j k : ℕ)
    (hjk : j ≤ k)
    (h : ∀ m, j ≤ m → m < k → stepClass θ m = b) :
    pathProb ℓ θ j k = stepProb ℓ b ^ (k - j) := by
  unfold pathProb
  rw [min_eq_left hjk, max_eq_right hjk]
  calc
    _ = ∏ _m ∈ Finset.Ico j k, stepProb ℓ b := by
      apply Finset.prod_congr rfl
      intro m hm
      obtain ⟨hm₁, hm₂⟩ := Finset.mem_Ico.mp hm
      rw [h m hm₁ hm₂]
    _ = _ := by rw [Finset.prod_const, Nat.card_Ico]

private lemma pathProb_step (ℓ θ : ℝ) (j : ℕ) :
    pathProb ℓ θ j (j + 1) = stepProb ℓ (stepClass θ j) := by
  have h := pathProb_flat ℓ θ (stepClass θ j) j (j + 1)
    (by omega) (by
      intro m hm hn
      have he : m = j := by omega
      rw [he])
  simpa using h

private lemma pathProb_block (ℓ θ : ℝ) (b : Bool) (j l : ℕ)
    (hjl : j + 2 ≤ l)
    (h : ∀ m, j ≤ m → m < l →
      pieceKind θ m = if b then .P2 else .P1) :
    pathProb ℓ θ j l = stepProb ℓ b ^ (l - j) := by
  apply pathProb_flat ℓ θ b j l (by omega)
  intro m hm hn
  unfold stepClass
  rw [h m hm hn]
  cases b <;> simp

private def concreteHit (ℓ θ : ℝ) (hℓ : 0 < ℓ) :
    PointwiseHittingSystem θ := by
  have hm := margin_pos ℓ hℓ
  have hm' := margin_lt ℓ hℓ
  have hlo (b : Bool) (d : ℕ) :
      margin ℓ * (1 : ℝ)⁻¹ * stepProb ℓ b ^ d ≤ stepProb ℓ b ^ d := by
    rw [inv_one, mul_one]
    exact mul_le_of_le_one_left (pow_nonneg (stepProb_pos ℓ b).le d) hm'.le
  have hhi (b : Bool) (d : ℕ) :
      stepProb ℓ b ^ d ≤ stepProb ℓ b ^ d / margin ℓ := by
    apply (le_div_iff₀ hm).mpr
    exact mul_le_of_le_one_right (pow_nonneg (stepProb_pos ℓ b).le d) hm'.le
  exact {
    F := pathProb ℓ θ
    f := pathProb ℓ θ
    fCirc := pathProb ℓ θ
    Fhom := fun b n => stepProb ℓ b ^ n
    fhom := fun b n => stepProb ℓ b ^ n
    Ublock := fun b n => stepProb ℓ b ^ n
    H := 1
    η := margin ℓ
    hH_ge := le_rfl
    hη_pos := hm
    hη_lt := hm'
    F_nonneg := fun j k => (pathProb_pos ℓ θ j k).le
    fCirc_le_F := fun _ _ => le_rfl
    fCirc_nonneg := fun j k => (pathProb_pos ℓ θ j k).le
    Fhom_pos := fun b n _ => pow_pos (stepProb_pos ℓ b) n
    fhom_pos := fun b n _ => pow_pos (stepProb_pos ℓ b) n
    fhom_le_Fhom := fun _ _ _ => le_rfl
    Fhom_le_H := fun _ _ _ => by simp
    Fhom_submult := fun b m n _ _ => (pow_add (stepProb ℓ b) m n).le
    fhom_supermult := fun b m n _ _ => (pow_add (stepProb ℓ b) m n).ge
    Fhom_one_le := fun b => by
      simpa using (stepProb_bounds ℓ hℓ b).2
    fhom_one_ge := fun b => by
      simpa using (stepProb_bounds ℓ hℓ b).1
    F_mult_fwd := fun j k l _ hjk hkl =>
      (pathProb_mul ℓ θ j k l hjk.le hkl.le).le
    fCirc_mult_fwd := fun j k l _ hjk hkl =>
      (pathProb_mul ℓ θ j k l hjk.le hkl.le).ge
    F_mult_bwd := fun j k l _ hjk hkl =>
      (pathProb_mul_rev ℓ θ j k l hjk.le hkl.le).le
    fCirc_mult_bwd := fun j k l _ hjk hkl =>
      (pathProb_mul_rev ℓ θ j k l hjk.le hkl.le).ge
    fCirc_step_fwd := fun j _ => by
      rw [pathProb_step]
      exact (stepProb_bounds ℓ hℓ _).1
    fCirc_step_bwd := fun j _ => by
      rw [pathProb_symm ℓ θ (j + 1) j, pathProb_step]
      exact (stepProb_bounds ℓ hℓ _).1
    F_step_fwd := fun j _ => by
      rw [pathProb_step]
      exact (stepProb_bounds ℓ hℓ _).2
    F_step_bwd := fun j _ => by
      rw [pathProb_symm ℓ θ (j + 1) j, pathProb_step]
      exact (stepProb_bounds ℓ hℓ _).2
    Ublock_nonneg := fun b d => pow_nonneg (stepProb_pos ℓ b).le d
    hom_lower_U := fun b d _ => hlo b d
    hom_upper_U := fun b d _ => hhi b d
    block_lower_U := fun b j l _ hjl h => by
      rw [pathProb_block ℓ θ b j l hjl h]
      exact hlo b _
    block_upper_U := fun b j l _ hjl h => by
      rw [pathProb_block ℓ θ b j l hjl h]
      exact hhi b _
    block_bwd_lower_U := fun b j l _ hjl h => by
      rw [pathProb_symm ℓ θ l j, pathProb_block ℓ θ b j l hjl h]
      exact hlo b _
    block_bwd_upper_U := fun b j l _ hjl h => by
      rw [pathProb_symm ℓ θ l j, pathProb_block ℓ θ b j l hjl h]
      exact hhi b _
    sym_const := 1
    hsym_pos := zero_lt_one
    F_sym_lo := fun k _ => by
      simpa only [inv_one, one_mul] using (pathProb_symm ℓ θ 1 k).le
    F_sym_hi := fun k _ => by
      simpa only [one_mul] using (pathProb_symm ℓ θ 1 k).ge
  }

private def trapTerm (ℓ θ : ℝ) (P : ℕ → Prop) [DecidablePred P]
    (i : ℕ) : ℝ :=
  if 2 ≤ i ∧ P i then
    pathProb ℓ θ 1 (i * i) * pathProb ℓ θ (i * i) 1
  else 0

private def trapTail (ℓ θ : ℝ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ∑' i : ℕ, trapTerm ℓ θ P i

private lemma trapTerm_nonneg (ℓ θ : ℝ) (P : ℕ → Prop) [DecidablePred P]
    (i : ℕ) :
    0 ≤ trapTerm ℓ θ P i := by
  unfold trapTerm
  split
  · exact mul_nonneg (pathProb_pos _ _ _ _).le (pathProb_pos _ _ _ _).le
  · exact le_rfl

private lemma trapTail_nonneg (ℓ θ : ℝ) (P : ℕ → Prop) [DecidablePred P] :
    0 ≤ trapTail ℓ θ P := by
  exact tsum_nonneg (trapTerm_nonneg ℓ θ P)

private lemma pathProb_geometric (ℓ θ : ℝ) (hℓ : 0 < ℓ)
    (i : ℕ) (hi : 2 ≤ i) :
    pathProb ℓ θ 1 (i * i) ≤ stepProb ℓ false ^ i := by
  have ho := stepProb_order ℓ hℓ
  have hk : 1 ≤ i * i := by nlinarith
  have hi' : i ≤ i * i - 1 := by
    have : i + 1 ≤ i * i := by nlinarith
    omega
  have hb : pathProb ℓ θ 1 (i * i) ≤ stepProb ℓ false ^ (i * i - 1) := by
    unfold pathProb
    rw [min_eq_left hk, max_eq_right hk]
    calc
      _ ≤ ∏ _m ∈ Finset.Ico 1 (i * i), stepProb ℓ false := by
        generalize Finset.Ico 1 (i * i) = s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert m s hm ih =>
          rw [Finset.prod_insert hm, Finset.prod_insert hm]
          refine mul_le_mul ?_ ih ?_ (stepProb_pos ℓ false).le
          · cases stepClass θ m
            · exact le_rfl
            · exact ho.1
          · exact (Finset.prod_pos (fun _ _ => stepProb_pos _ _)).le
      _ = _ := by rw [Finset.prod_const, Nat.card_Ico]
  exact hb.trans (pow_le_pow_of_le_one (stepProb_pos ℓ false).le ho.2.le hi')

private lemma trapTerm_summable (ℓ θ : ℝ) (hℓ : 0 < ℓ)
    (P : ℕ → Prop) [DecidablePred P] :
    Summable (trapTerm ℓ θ P) := by
  have hr := stepProb_pos ℓ false
  have hr' := (stepProb_order ℓ hℓ).2
  refine Summable.of_nonneg_of_le (trapTerm_nonneg ℓ θ P) ?_
    (summable_geometric_of_lt_one hr.le hr')
  intro i
  unfold trapTerm
  split
  · rename_i h
    have hb := pathProb_geometric ℓ θ hℓ i h.1
    have hone : stepProb ℓ false ^ i ≤ 1 := by
      simpa using (pow_le_pow_of_le_one hr.le hr'.le (Nat.zero_le i))
    rw [pathProb_symm ℓ θ (i * i) 1]
    exact (mul_le_of_le_one_right (pathProb_pos _ _ _ _).le
      (hb.trans hone)).trans hb
  · exact pow_nonneg hr.le i

private lemma pathProb_le_tail (ℓ θ : ℝ) (hℓ : 0 < ℓ)
    (P : ℕ → Prop) [DecidablePred P] (i : ℕ)
    (hi : 2 ≤ i) (hp : P i) :
    pathProb ℓ θ 1 (i * i) * pathProb ℓ θ (i * i) 1 ≤
      trapTail ℓ θ P := by
  have h := (trapTerm_summable ℓ θ hℓ P).le_tsum i
    (fun j _ => trapTerm_nonneg ℓ θ P j)
  change trapTerm ℓ θ P i ≤ trapTail ℓ θ P at h
  rw [show trapTerm ℓ θ P i =
    pathProb ℓ θ 1 (i * i) * pathProb ℓ θ (i * i) 1 from
      if_pos ⟨hi, hp⟩] at h
  exact h

private lemma trapTail_mono (ℓ θ : ℝ) (hℓ : 0 < ℓ)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i → Q i) :
    trapTail ℓ θ P ≤ trapTail ℓ θ Q := by
  unfold trapTail
  refine (trapTerm_summable ℓ θ hℓ P).tsum_le_tsum ?_
    (trapTerm_summable ℓ θ hℓ Q)
  intro i
  by_cases hi : 2 ≤ i ∧ P i
  · have hj : 2 ≤ i ∧ Q i := ⟨hi.1, h i hi.2⟩
    simp only [trapTerm, if_pos hi, if_pos hj, le_refl]
  · rw [show trapTerm ℓ θ P i = 0 from if_neg hi]
    exact trapTerm_nonneg ℓ θ Q i

private def concreteHeat (ℓ θ Λ t : ℝ) : ℝ :=
  t⁻¹ * t ^ (-(1 : ℝ) / 2) *
    trapTail ℓ θ (fun i => t ≤ (Λ ^ (i * i)) ^ 2)

private lemma concreteHeat_pos (ℓ θ Λ : ℝ) (hℓ : 0 < ℓ) (hΛ : 1 < Λ)
    (t : ℝ) (ht : 0 < t) :
    0 < concreteHeat ℓ θ Λ t := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t hΛ
  let i := n + 2
  have hi : 2 ≤ i := by unfold i; omega
  have he : t ≤ (Λ ^ (i * i)) ^ 2 := by
    rw [← pow_mul]
    apply hn.le.trans
    apply pow_le_pow_right₀ hΛ.le
    unfold i
    nlinarith
  have hb := pathProb_le_tail ℓ θ hℓ
    (fun j => t ≤ (Λ ^ (j * j)) ^ 2) i hi he
  unfold concreteHeat
  apply mul_pos (by positivity)
  exact lt_of_lt_of_le
    (mul_pos (pathProb_pos ℓ θ 1 (i * i)) (pathProb_pos ℓ θ (i * i) 1)) hb

private lemma concreteHeat_anti (ℓ θ Λ : ℝ) (hℓ : 0 < ℓ)
    (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    concreteHeat ℓ θ Λ t ≤ concreteHeat ℓ θ Λ s := by
  have ht := hs.trans_le hst
  unfold concreteHeat
  refine mul_le_mul ?_
    (trapTail_mono ℓ θ hℓ
      (fun i => t ≤ (Λ ^ (i * i)) ^ 2)
      (fun i => s ≤ (Λ ^ (i * i)) ^ 2)
      (fun _ h => hst.trans h))
    (trapTail_nonneg _ _ _) (by positivity)
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · simpa only [one_div] using one_div_le_one_div_of_le hs hst
  · exact Real.rpow_le_rpow_of_nonpos hs hst (by norm_num)

private lemma concreteHeat_lower (ℓ θ Λ : ℝ) (hℓ : 0 < ℓ)
    (t : ℝ) (ht : 1 ≤ t) (i : ℕ) (hi : 2 ≤ i)
    (he : t ≤ (Λ ^ (i * i)) ^ 2)
    (hg : 0 ≤ pathProb ℓ θ 1 (i * i) - Real.exp (-1 * t))
    (hb : 0 ≤ pathProb ℓ θ (i * i) 1 - Real.exp (-1 * t)) :
    t⁻¹ * t ^ (-(1 : ℝ) / 2) *
      (pathProb ℓ θ 1 (i * i) - Real.exp (-1 * t)) *
      (pathProb ℓ θ (i * i) 1 - Real.exp (-1 * t)) ≤
        concreteHeat ℓ θ Λ t := by
  have ht' : 0 < t := by linarith
  have htail := pathProb_le_tail ℓ θ hℓ
    (fun j => t ≤ (Λ ^ (j * j)) ^ 2) i hi he
  unfold concreteHeat
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ htail
  exact mul_le_mul
    (sub_le_self _ (Real.exp_pos _).le)
    (sub_le_self _ (Real.exp_pos _).le)
    hb (pathProb_pos _ _ _ _).le

private lemma concreteHeat_upper (ℓ θ Λ : ℝ) (hℓ : 0 < ℓ) (hΛ : 1 < Λ)
    (t : ℝ) (ht : Real.exp 2 ≤ t) (n : ℕ) (hn : 1 ≤ n) :
    let L := Real.sqrt t / Real.log t
    concreteHeat ℓ θ Λ t ≤ (1 / t) *
      (1 * L ^ 2 * Real.exp (-1 * t / L ^ 2) +
       (1 - (1 / 2 : ℝ)) ^ n +
       1 * Real.sqrt ((4 * (n : ℝ)) / t) *
         trapTail ℓ θ (fun i => L < Λ ^ (i * i))) := by
  dsimp only
  have ht' : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht
  have hΛ' : 0 < Λ := by linarith
  have hlog := Real.log_le_log (Real.exp_pos 2) ht
  rw [Real.log_exp] at hlog
  have hL : Real.sqrt t / Real.log t < Real.sqrt t := by
    exact div_lt_self (Real.sqrt_pos.2 ht') (by linarith)
  have htail :
      trapTail ℓ θ (fun i => t ≤ (Λ ^ (i * i)) ^ 2) ≤
        trapTail ℓ θ (fun i => Real.sqrt t / Real.log t < Λ ^ (i * i)) := by
    apply trapTail_mono ℓ θ hℓ
    intro i hi
    apply hL.trans_le
    have h := Real.sqrt_le_sqrt hi
    rw [Real.sqrt_sq (pow_nonneg hΛ'.le _)] at h
    exact h
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs : t ^ (-(1 : ℝ) / 2) ≤ Real.sqrt ((4 * (n : ℝ)) / t) := by
    rw [neg_div, Real.rpow_neg ht'.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) ht'.le
  unfold concreteHeat
  rw [mul_assoc, ← one_div t]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_add_of_nonneg_of_le
  · apply add_nonneg
    · positivity
    · exact pow_nonneg (by norm_num) _
  · rw [one_mul]
    exact mul_le_mul hs htail (trapTail_nonneg _ _ _) (Real.sqrt_nonneg _)

private def concreteDecay (ℓ Λ θ : ℝ) (hℓ : 0 < ℓ) (hΛ : 1 < Λ)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    PointwiseDecaySystem θ Λ where
  hθ0 := h0
  hθ1 := h1
  hΛ := hΛ
  hit := concreteHit ℓ θ hℓ
  Point := Unit
  p := fun t _ => concreteHeat ℓ θ Λ t
  q := concreteHeat ℓ θ Λ
  p_pos := fun t _ ht => concreteHeat_pos ℓ θ Λ hℓ hΛ t ht
  q_pos := concreteHeat_pos ℓ θ Λ hℓ hΛ
  q_antitone := concreteHeat_anti ℓ θ Λ hℓ
  harnack := by
    intro x
    refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
    intro t ht
    simp only [inv_one, one_mul]
    exact ⟨concreteHeat_anti ℓ θ Λ hℓ t (t + 1) (by linarith) (by linarith),
      concreteHeat_anti ℓ θ Λ hℓ (t - 1) t (by linarith) (by linarith)⟩
  c_lo := 1
  C_lo := 1
  c_exp_lo := 1
  T_lo := 1
  hc_lo := zero_lt_one
  hC_lo := zero_lt_one
  hc_exp_lo := zero_lt_one
  hT_lo := le_rfl
  q_lower_step := by
    intro t ht i hi he
    simp only [one_mul]
    exact concreteHeat_lower ℓ θ Λ hℓ t ht i hi he
  C_up := 1
  c_up := 1
  δ := 1 / 2
  T_up := Real.exp 2
  hC_up := zero_lt_one
  hc_up := zero_lt_one
  hδ_pos := by norm_num
  hδ_lt := by norm_num
  hT_up := le_rfl
  q_upper_split := by
    intro t ht n hn
    exact concreteHeat_upper ℓ θ Λ hℓ hΛ t ht n hn

private lemma homogeneous_one (ℓ : ℝ) (n : ℕ) :
    stepProb ℓ false ^ n = Real.exp (-(n : ℝ) / (ℓ + 1)) := by
  change Real.exp (-1 / (ℓ + 1)) ^ n = _
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma homogeneous_two (ℓ : ℝ) (n : ℕ) :
    stepProb ℓ true ^ n = Real.exp (-(n : ℝ)) := by
  change Real.exp (-1) ^ n = _
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma homogeneous_recurrence (N : ℕ) (hN : 1 ≤ N)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → 1 - ε ≤ Real.exp (-(N : ℝ) / (ℓ + 1)) := by
  have hN' : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  refine ⟨(N : ℝ) / ε, by positivity, ?_⟩
  intro ℓ hℓge
  have hℓpos : 0 < ℓ + 1 := by
    have : 0 < (N : ℝ) / ε := by positivity
    linarith
  have hdiv : -ε ≤ -(N : ℝ) / (ℓ + 1) := by
    apply (le_div_iff₀ hℓpos).mpr
    have hmul : (N : ℝ) ≤ ℓ * ε := (div_le_iff₀ hε).mp hℓge
    nlinarith
  have he := Real.add_one_le_exp (-(N : ℝ) / (ℓ + 1))
  linarith

theorem exists_pointwiseSurfaceFamily : Nonempty PointwiseSurfaceFamily := by
  exact ⟨{
    Surface := ℝ × ℝ
    Metric := ℝ
    isConnectedCompleteBoundedGeom := fun _ _ => True
    comparableMetrics := fun _ _ _ C => 0 < C
    surfacePoint := fun _ => Unit
    surfacePoint_nonempty := fun _ => ⟨()⟩
    diagHeatKernel := fun M θ t _ => concreteHeat M.1 θ M.2 t
    carrier := fun ℓ Λ _ _ => (ℓ, Λ)
    metricOf := fun _ _ θ _ _ _ _ => θ
    geom_ok := fun _ _ _ _ _ _ _ => True.intro
    metrics_comp := fun _ _ _ _ _ _ _ _ _ _ =>
      ⟨1, zero_lt_one, zero_lt_one⟩
    decaySystem := concreteDecay
    pointEquiv := fun _ _ _ _ _ _ _ => Equiv.refl Unit
    diagHeatKernel_eq := fun _ _ _ _ _ _ _ _ _ => rfl
    Fhom2 := fun n => Real.exp (-(n : ℝ))
    fhom2 := fun n => Real.exp (-(n : ℝ))
    Fhom1 := fun ℓ n => Real.exp (-(n : ℝ) / (ℓ + 1))
    fhom1 := fun ℓ n => Real.exp (-(n : ℝ) / (ℓ + 1))
    hom2_eq := fun ℓ _ _ _ _ _ _ n =>
      ⟨homogeneous_two ℓ n, homogeneous_two ℓ n⟩
    hom1_eq := fun ℓ _ _ _ _ _ _ n =>
      ⟨homogeneous_one ℓ n, homogeneous_one ℓ n⟩
    recurrence_hit := fun N hN ε hε _ => homogeneous_recurrence N hN ε hε
  }⟩

private def kTwo : FiniteMultiGraph (Fin 2) where
  Edge := Unit
  instFintypeEdge := inferInstance
  src := fun _ => 0
  dst := fun _ => 1
  loopless := fun _ => by decide

private def kWeight : kTwo.Edge → ℝ := fun _ => 1

private def kMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  killedGenerator kTwo kWeight 0

private lemma kMatrix_entries :
    kMatrix 0 0 = -2 ∧ kMatrix 0 1 = 1 ∧
    kMatrix 1 0 = 1 ∧ kMatrix 1 1 = -1 := by
  have hsrc (e : kTwo.Edge) : kTwo.src e = 0 := rfl
  have hdst (e : kTwo.Edge) : kTwo.dst e = 1 := rfl
  have hcard : Fintype.card kTwo.Edge = 1 := by
    change Fintype.card Unit = 1
    simp
  norm_num [kMatrix, killedGenerator, graphGenerator,
    FiniteMultiGraph.conductance, kWeight, hsrc, hdst, hcard,
    Fin.sum_univ_two, Finset.sum_const]

private lemma kEigenColumn (a b d : ℝ)
    (ha : -2 * a + b = -d * a)
    (hb : a - b = -d * b)
    (σ : ℝ) (v : Fin 2) :
    a * killedHeatKernel kTwo kWeight 0 σ 0 v +
      b * killedHeatKernel kTwo kWeight 0 σ 1 v =
    Real.exp (-d * σ) *
      (a * (if (0 : Fin 2) = v then 1 else 0) +
       b * (if (1 : Fin 2) = v then 1 else 0)) := by
  obtain ⟨h00, h01, h10, h11⟩ := kMatrix_entries
  let f : ℝ → ℝ := fun t =>
    a * matExp (t • kMatrix) 0 v + b * matExp (t • kMatrix) 1 v
  have halg (x y : ℝ) :
      a * (-2 * x + 1 * y) + b * (1 * x + -1 * y) =
        -d * (a * x + b * y) := by
    calc
      _ = (-2 * a + b) * x + (a - b) * y := by ring
      _ = _ := by rw [ha, hb]; ring
  have hf (t : ℝ) : HasDerivAt f (-d * f t) t := by
    have h := ((hasDerivAt_matExp_smul kMatrix t 0 v).1.const_mul a).add
      ((hasDerivAt_matExp_smul kMatrix t 1 v).1.const_mul b)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11] at h
    rw [halg] at h
    exact h
  let g : ℝ → ℝ := fun t => Real.exp (d * t) * f t
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have h := (((hasDerivAt_id' t).const_mul d).exp).mul (hf t)
    convert h using 1 <;> ring
  have hconst : g σ = g 0 :=
    is_const_of_deriv_eq_zero
      (show Differentiable ℝ g from fun t => (hg t).differentiableAt)
      (fun t => (hg t).deriv) σ 0
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hconst
  have heq : f σ = Real.exp (-d * σ) * f 0 := by
    rw [neg_mul, Real.exp_neg, ← hconst]
    rw [inv_mul_cancel_left₀ (Real.exp_pos _).ne']
  simpa only [f, zero_smul, matExp_zero, Matrix.one_apply,
    killedHeatKernel, kMatrix] using heq

private def golden : ℝ := (1 + Real.sqrt 5) / 2

private def normalization : ℝ := (Real.sqrt (1 + golden ^ 2))⁻¹

private def kNu (j : Fin 2) : ℝ :=
  if j = 0 then 2 - golden else 1 + golden

private def kBasis (j v : Fin 2) : ℝ :=
  if j = 0 then
    if v = 0 then normalization else normalization * golden
  else
    if v = 0 then normalization * (-golden) else normalization

private lemma golden_sq : golden ^ 2 = golden + 1 := by
  unfold golden
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma normalization_sq :
    normalization ^ 2 * (1 + golden ^ 2) = 1 := by
  unfold normalization
  rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

private lemma kSpectral (σ : ℝ) (ξ : Fin 2 → ℝ) :
    ∑ j : Fin 2, Real.exp (-(kNu j) * σ) *
        (∑ v : Fin 2, kBasis j v * ξ v) ^ 2 =
      ∑ u : Fin 2, ∑ v : Fin 2,
        ξ u * killedHeatKernel kTwo kWeight 0 σ u v * ξ v := by
  let K := killedHeatKernel kTwo kWeight 0 σ
  have act (a b d : ℝ)
      (ha : -2 * a + b = -d * a)
      (hb : a - b = -d * b) :
      Real.exp (-d * σ) * (a * ξ 0 + b * ξ 1) =
        (a * K 0 0 + b * K 1 0) * ξ 0 +
        (a * K 0 1 + b * K 1 1) * ξ 1 := by
    dsimp only [K]
    rw [kEigenColumn a b d ha hb σ 0, kEigenColumn a b d ha hb σ 1]
    simp <;> ring
  have h₀ := act 1 golden (2 - golden)
    (by ring) (by nlinarith [golden_sq])
  have h₁ := act (-golden) 1 (1 + golden)
    (by nlinarith [golden_sq]) (by ring)
  calc
    _ = normalization ^ 2 *
        ((Real.exp (-(2 - golden) * σ) * (1 * ξ 0 + golden * ξ 1)) *
            (1 * ξ 0 + golden * ξ 1) +
         (Real.exp (-(1 + golden) * σ) * (-golden * ξ 0 + 1 * ξ 1)) *
            (-golden * ξ 0 + 1 * ξ 1)) := by
      simp [Fin.sum_univ_two, kNu, kBasis] <;> ring
    _ = (normalization ^ 2 * (1 + golden ^ 2)) *
        (∑ u : Fin 2, ∑ v : Fin 2,
          ξ u * killedHeatKernel kTwo kWeight 0 σ u v * ξ v) := by
      rw [h₀, h₁]
      simp only [K, Fin.sum_univ_two]
      ring
    _ = _ := by rw [normalization_sq, one_mul]

private lemma kSpectral_diag (σ : ℝ) (x : Fin 2) :
    ∑ j : Fin 2, Real.exp (-(kNu j) * σ) * (kBasis j x) ^ 2 =
      killedHeatKernel kTwo kWeight 0 σ x x := by
  have h := kSpectral σ (fun v => if v = x then 1 else 0)
  have hx : x = 0 ∨ x = 1 := by omega
  rcases hx with rfl | rfl <;> simpa [Fin.sum_univ_two] using h

private lemma finTwo_subsequence (x : ℕ → Fin 2) :
    ∃ (u : Fin 2) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, x (φ k) = u := by
  have hex : ∃ u : Fin 2, ∀ n : ℕ, ∃ k : ℕ, n < k ∧ x k = u := by
    by_contra! h
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := h 1
    let m := a + b + 1
    have h₀ := ha m (by unfold m; omega)
    have h₁ := hb m (by unfold m; omega)
    have hx : x m = 0 ∨ x m = 1 := by omega
    exact hx.elim h₀ h₁
  obtain ⟨u, hu⟩ := hex
  choose f hf hxf using hu
  let φ : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (f 0) (fun _ y => f y)
  refine ⟨u, φ, strictMono_nat_of_lt_succ (fun n => hf (φ n)), ?_⟩
  intro k
  cases k with
  | zero => exact hxf 0
  | succ k => exact hxf (φ k)

theorem exists_surfaceLimitData_K2 :
    ∃ (G : FiniteMultiGraph (Fin 2)) (w : G.Edge → ℝ),
      (∀ e, 0 ≤ w e) ∧ Nonempty (SurfaceLimitData G w 0) := by
  let a : ℕ → ℝ := fun m => (m : ℝ) + 1
  have ha (m : ℕ) : 0 < a m := by
    unfold a
    positivity
  have htop : Tendsto a atTop atTop := by
    refine tendsto_atTop_mono ?_
      (show Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop from
        tendsto_natCast_atTop_atTop)
    intro m
    exact le_add_of_nonneg_right zero_le_one
  have hcancel (m : ℕ) (u : ℝ) : a m * (u / a m) = u := by
    have h := ha m
    field_simp
  refine ⟨kTwo, kWeight, fun _ => zero_le_one, ?_⟩
  refine ⟨{
    N := 2
    hN := by simp
    κ := 1
    hκ := zero_lt_one
    a := a
    ha_pos := ha
    ha_top := htop
    X := fun _ => Fin 2
    hX_ne := fun _ => inferInstance
    pX := fun m τ x => killedHeatKernel kTwo kWeight 0 (τ / a m) x x / a m
    lam := fun m j => kNu j / a m
    psi := fun _ j x => kBasis j x
    rem := fun _ _ _ => 0
    c₁ := 1
    C_rem := 0
    hc₁ := zero_lt_one
    hC_rem := le_rfl
    spectral_eq := ?_
    rem_nonneg := fun _ _ _ _ => le_rfl
    rem_le := fun _ _ _ _ => by simp
    pX_bddAbove := fun _ _ _ => (Set.finite_range _).bddAbove
    nu := kNu
    b := kBasis
    q_spectral := fun σ ξ _ => kSpectral σ ξ
    lam_tendsto := ?_
    pointed_subseq := ?_
    deepPoint := fun u _ => u
    deep_tendsto := fun _ _ => tendsto_const_nhds
  }⟩
  · intro m τ x _
    rw [hcancel, mul_zero, add_zero, ← kSpectral_diag (τ / a m) x]
    apply Finset.sum_congr rfl
    intro j _
    rw [show -(kNu j) * (τ / a m) = -(kNu j / a m) * τ by ring]
  · intro j
    simp only [hcancel, one_mul]
    exact tendsto_const_nhds
  · intro ψ _ x
    obtain ⟨u, φ, hφ, hx⟩ := finTwo_subsequence x
    refine ⟨φ, (fun v => if v = u then 1 else 0), hφ, ?_, ?_, ?_⟩
    · intro v
      by_cases hv : v = u <;> simp [hv]
    · simp
    · intro j
      simpa [hx, mul_ite] using
        (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => kBasis j u) atTop (𝓝 (kBasis j u)))

private lemma largeArea (i N s C q : ℝ)
    (hi : 0 < i) (hN : 0 < N) (hs : 0 < s) (hC : 0 < C) :
    ∃ a : ℝ, 0 < a ∧ i ≤ a * s ∧ q / a ≤ 1 ∧
      Real.exp (-1 * (a * s / i)) ≤ C / (a * N) := by
  let d := s / i / 2
  have hd : 0 < d := by unfold d; positivity
  let a := max (max 1 (i / s)) (max q (N / (C * d ^ 2)))
  have hleft : max 1 (i / s) ≤ a := le_max_left _ _
  have hright : max q (N / (C * d ^ 2)) ≤ a := le_max_right _ _
  have ha₁ : 1 ≤ a := (le_max_left _ _).trans hleft
  have ha : 0 < a := zero_lt_one.trans_le ha₁
  have hi' : i / s ≤ a := (le_max_right _ _).trans hleft
  have hq : q ≤ a := (le_max_left _ _).trans hright
  have hN' : N / (C * d ^ 2) ≤ a := (le_max_right _ _).trans hright
  have hN'' : N ≤ a * (C * d ^ 2) :=
    (div_le_iff₀ (by positivity : 0 < C * d ^ 2)).mp hN'
  have hexp : (a * d) ^ 2 ≤ Real.exp (a * s / i) := by
    have he : a * d ≤ Real.exp (a * d) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [show a * s / i = a * d + a * d by unfold d; ring,
      Real.exp_add, sq]
    exact mul_self_le_mul_self (by positivity) he
  refine ⟨a, ha, (div_le_iff₀ hs).mp hi', ?_, ?_⟩
  · apply (div_le_iff₀ ha).mpr
    simpa using hq
  · rw [neg_one_mul, Real.exp_neg, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (mul_pos ha hN)).mpr
    calc
      1 * (a * N) ≤ a * (a * (C * d ^ 2)) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hN'' ha.le
      _ = C * (a * d) ^ 2 := by ring
      _ ≤ C * Real.exp (a * s / i) := mul_le_mul_of_nonneg_left hexp hC.le

theorem exists_supSurfaceFamily : Nonempty SupSurfaceFamily := by
  refine ⟨{
    Surface := Unit
    Metric := Bool
    isConnectedCompleteBoundedGeom := fun _ _ => True
    comparableMetrics := fun _ _ _ C => 0 < C
    supHeatKernel := fun _ g t => if g then 1 else Real.exp (-1 * t)
    c_hyp := 1
    C_hyp := 1
    hc_hyp := zero_lt_one
    hC_hyp := zero_lt_one
    κ := 1
    hκ := zero_lt_one
    joinFromGraphs := ?_
  }⟩
  intro V instF instD instNE G _hconn w₁ w₂ _hw₁ _hw₂ uStar vStar s hs C₀ hC₀
  let N : ℕ → ℝ := fun i => (Fintype.card (V i) : ℝ)
  have hN (i : ℕ) : 0 < N i := by
    unfold N
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (V i))
  let q₁ : ℕ → ℝ := fun i =>
    Finset.univ.sup' Finset.univ_nonempty
      (fun v => killedHeatKernel (G i) (w₁ i) (vStar i) (s i / (i : ℝ)) v v)
  let q₂ : ℕ → ℝ := fun i =>
    killedHeatKernel (G i) (w₂ i) (vStar i) (s i) (uStar i) (uStar i)
  have hex (i : ℕ) :
      ∃ a : ℝ, 1 ≤ i →
        0 < a ∧ (i : ℝ) ≤ a * s i ∧ q₂ i / a ≤ 1 ∧
          Real.exp (-1 * (a * s i / (i : ℝ))) ≤ C₀ / (a * N i) := by
    by_cases hi : 1 ≤ i
    · have hi' : (0 : ℝ) < i := by
        exact_mod_cast (show 0 < i by omega)
      obtain ⟨a, ha⟩ := largeArea (i : ℝ) (N i) (s i) C₀ (q₂ i)
        hi' (hN i) (hs i) hC₀
      exact ⟨a, fun _ => ha⟩
    · exact ⟨1, fun h => False.elim (hi h)⟩
  choose a ha using hex
  refine ⟨(), false, true, 1,
    a, (fun i _ => q₁ i / a i), (fun i _ => q₂ i / a i),
    zero_lt_one, True.intro, True.intro, zero_lt_one, ?_, ?_, ?_⟩
  · intro t _
    exact Real.exp_pos _
  · intro s' t _ hst
    apply Real.exp_le_exp.mpr
    linarith
  · intro i hi
    obtain ⟨hpos, ht, hq, he⟩ := ha i hi
    have heps : 0 ≤ C₀ / (a i * N i) :=
      (div_pos hC₀ (mul_pos hpos (hN i))).le
    simp only [div_one, one_mul]
    refine ⟨hpos, ht, ⟨?_, ?_⟩, he, ?_, ?_⟩
    · exact le_add_of_nonneg_right heps
    · exact sub_le_self _ heps
    · exact (le_max_right _ _).trans (le_add_of_nonneg_right heps)
    · exact (sub_le_self _ heps).trans hq

end

end HeatKernelQI.Witnesses

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatKernelQI.Defs

/-!
# Island Mass Estimate (Lemma 4.2 / `lem:mass`)
-/

@[expose] public section

open scoped BigOperators

namespace HeatKernelQI

private lemma mass_sum_fin (f : ℕ → ℕ) (r : ℕ) :
    (∑ j : Fin r, f j.val) = ∑ j ∈ Finset.range r, f j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
    exact congrArg (fun s => s + f r) ih

private lemma mass_sum_choose (k : ℕ) :
    (∑ l : Fin (k + 1), Nat.choose k l.val) = 2 ^ k := by
  rw [mass_sum_fin (fun j => Nat.choose k j)]
  simpa [show (1 : ℕ) + 1 = 2 by decide] using (add_pow (1 : ℕ) 1 k).symm

private lemma mass_sum_row (b k : ℕ) :
    (∑ l : Fin (k + 1), b * Nat.choose k l.val * 16 ^ k) =
      b * 32 ^ k := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, mass_sum_choose, mul_assoc,
    ← mul_pow, show (2 : ℕ) * 16 = 32 by decide]

private lemma mass_geom_bound (K : ℕ) :
    (∑ k : Fin (K + 1), (32 : ℕ) ^ k.val) ≤ 2 * 32 ^ K := by
  rw [mass_sum_fin (fun j => (32 : ℕ) ^ j)]
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma mass_block_bound (b K : ℕ) :
    (∑ k : Fin (K + 1), ∑ l : Fin (k.val + 1),
      b * Nat.choose k.val l.val * 16 ^ k.val) ≤
        b * (2 * 32 ^ K) := by
  simp only [mass_sum_row]
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left b (mass_geom_bound K)

private lemma mass_A_step (n m : ℕ) (hm : m < n) :
    islandA n m =
      n ^ 2 * 32 ^ (islandK n (m + 1)) * islandA n (m + 1) := by
  unfold islandA
  rw [show n - m = n - (m + 1) + 1 by omega, islandARev,
    show n - (n - (m + 1)) = m + 1 by omega]

private lemma mass_A_weighted_le (n m : ℕ) (hm : m < n) :
    32 ^ (islandK n (m + 1)) * islandA n (m + 1) ≤ islandA n m := by
  have hn : 0 < n := by omega
  rw [mass_A_step n m hm, mul_assoc]
  exact Nat.le_mul_of_pos_left _ (by positivity)

private lemma mass_A_le_initial (n m : ℕ) (hm : m ≤ n) :
    islandA n m ≤ islandA n 0 := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    calc
      islandA n (m + 1) ≤
          32 ^ (islandK n (m + 1)) * islandA n (m + 1) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ islandA n m := mass_A_weighted_le n m hm
      _ ≤ islandA n 0 := ih (by omega)

private lemma mass_island_bound (n : ℕ) (i : Fin n) :
    (∑ k : Fin (islandK n (i.val + 1) + 1),
      ∑ l : Fin (k.val + 1), islandCellMass n ⟨i, k, l⟩) ≤
        2 ^ n * 2 * islandA n 0 := by
  have ht : islandTheta n (i.val + 1) ≤ 2 ^ n := by
    unfold islandTheta
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)
  have ha :
      32 ^ (islandK n (i.val + 1)) * islandA n (i.val + 1) ≤
        islandA n 0 :=
    (mass_A_weighted_le n i.val i.isLt).trans
      (mass_A_le_initial n i.val (Nat.le_of_lt i.isLt))
  calc
    _ ≤ (islandTheta n (i.val + 1) * islandA n (i.val + 1)) *
          (2 * 32 ^ (islandK n (i.val + 1))) :=
      mass_block_bound
        (islandTheta n (i.val + 1) * islandA n (i.val + 1))
        (islandK n (i.val + 1))
    _ = islandTheta n (i.val + 1) * 2 *
          (32 ^ (islandK n (i.val + 1)) * islandA n (i.val + 1)) := by
      ring
    _ ≤ 2 ^ n * 2 * islandA n 0 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 2 ht) ha

private lemma mass_imass_bound (n : ℕ) :
    islandIMass n ≤ n * (2 ^ n * 2 * islandA n 0) := by
  calc
    islandIMass n =
        ∑ i : Fin n, ∑ k : Fin (islandK n (i.val + 1) + 1),
          ∑ l : Fin (k.val + 1), islandCellMass n ⟨i, k, l⟩ := by
      simp only [islandIMass, IslandCell, Fintype.sum_sigma]
    _ ≤ ∑ _i : Fin n, 2 ^ n * 2 * islandA n 0 := by
      apply Finset.sum_le_sum
      intro i _
      exact mass_island_bound n i
    _ = n * (2 ^ n * 2 * islandA n 0) := by
      simp [Finset.sum_const, nsmul_eq_mul]

private lemma mass_succ_le_two_pow (n : ℕ) :
    n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma mass_total_base (n : ℕ) (hn : 2 ≤ n) :
    islandTotalMass n ≤ 2 ^ (20 * islandK n 0) * islandA n 0 := by
  have h₁ := mass_succ_le_two_pow n
  have h₂ : n ≤ 2 ^ n := by omega
  have hk : islandK n 0 = n := by simp [islandK]
  calc
    islandTotalMass n ≤ (n + 1) * (n * (2 ^ n * 2 * islandA n 0)) :=
      Nat.mul_le_mul_left (n + 1) (mass_imass_bound n)
    _ ≤ 2 ^ n * (2 ^ n * (2 ^ n * 2 * islandA n 0)) :=
      Nat.mul_le_mul h₁ (Nat.mul_le_mul_right _ h₂)
    _ = 2 ^ (n + n + n + 1) * islandA n 0 := by
      simp only [pow_add, pow_one]
      ring
    _ ≤ 2 ^ (20 * islandK n 0) * islandA n 0 := by
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      rw [hk]
      omega

private lemma mass_factor_bound (n m : ℕ) :
    2 ^ (20 * islandK n m) * (n ^ 2 * 32 ^ (islandK n (m + 1))) ≤
      2 ^ (20 * islandK n (m + 1)) := by
  have hn : n ≤ 2 ^ n := by
    have h := mass_succ_le_two_pow n
    omega
  have hk : n ≤ islandK n m := by
    unfold islandK
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hd : islandK n (m + 1) = islandK n m * 2 := by
    unfold islandK
    rw [pow_succ, mul_assoc]
  calc
    _ ≤ 2 ^ (20 * islandK n m) *
          ((2 ^ n) ^ 2 * 32 ^ (islandK n (m + 1))) :=
      Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2))
    _ = 2 ^ (20 * islandK n m + (n * 2 + 5 * islandK n (m + 1))) := by
      rw [show (32 : ℕ) = 2 ^ 5 by decide, ← pow_mul, ← pow_mul,
        ← pow_add, ← pow_add]
    _ ≤ 2 ^ (20 * islandK n (m + 1)) := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      omega

private lemma mass_total_bound (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ n) :
    islandTotalMass n ≤ 2 ^ (20 * islandK n m) * islandA n m := by
  induction m with
  | zero => exact mass_total_base n hn
  | succ m ih =>
    calc
      islandTotalMass n ≤ 2 ^ (20 * islandK n m) * islandA n m :=
        ih (by omega)
      _ = (2 ^ (20 * islandK n m) *
            (n ^ 2 * 32 ^ (islandK n (m + 1)))) * islandA n (m + 1) := by
        rw [mass_A_step n m hm, ← mul_assoc]
      _ ≤ 2 ^ (20 * islandK n (m + 1)) * islandA n (m + 1) :=
        Nat.mul_le_mul_right _ (mass_factor_bound n m)

private lemma mass_ARev_pos (n : ℕ) (hn : 0 < n) (d : ℕ) :
    0 < islandARev n d := by
  induction d with
  | zero => simp [islandARev]
  | succ d ih =>
    rw [islandARev]
    exact Nat.mul_pos (by positivity) ih

private lemma mass_origin_eq (n : ℕ) (i : Fin n) :
    islandMass n (islandOrigin n i) =
      islandTheta n (i.val + 1) * islandA n (i.val + 1) := by
  simp [islandOrigin, islandMass, islandCellMass]

private lemma mass_exp_bound (k : ℕ) :
    (2 : ℝ) ^ (20 * k) ≤ Real.exp (20 * (k : ℝ)) := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    (2 : ℝ) ^ (20 * k) ≤ (Real.exp 1) ^ (20 * k) :=
      pow_le_pow_left₀ (by norm_num) h _
    _ = Real.exp (20 * (k : ℝ)) := by
      rw [← Real.exp_nat_mul]
      norm_num

/-- **Lemma 4.2 (`lem:mass`):** There is a constant `C₁ > 0` independent of `n` such that for all
`n ≥ 2` and all `i : Fin n` (representing island `1 ≤ i.1 + 1 ≤ n`),
`N / μ(o_i) ≤ exp(C₁ * k_i)`. -/
theorem lem_mass :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (i : Fin n),
        (islandTotalMass n : ℝ) / (islandMass n (islandOrigin n i) : ℝ) ≤
          Real.exp (C₁ * (islandK n (i.1 + 1) : ℝ)) := by
  refine ⟨20, by norm_num, ?_⟩
  intro n hn i
  have ht : 0 < islandTheta n (i.val + 1) := by
    unfold islandTheta
    positivity
  have ha : 0 < islandA n (i.val + 1) := by
    unfold islandA
    exact mass_ARev_pos n (by omega) _
  have hμ : 0 < islandMass n (islandOrigin n i) := by
    rw [mass_origin_eq]
    exact Nat.mul_pos ht ha
  have hμr : (0 : ℝ) < (islandMass n (islandOrigin n i) : ℝ) := by
    exact_mod_cast hμ
  have hbound :
      islandTotalMass n ≤
        2 ^ (20 * islandK n (i.val + 1)) * islandMass n (islandOrigin n i) := by
    rw [mass_origin_eq]
    exact (mass_total_bound n hn (i.val + 1) i.isLt).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ht))
  calc
    (islandTotalMass n : ℝ) / (islandMass n (islandOrigin n i) : ℝ) ≤
        (2 : ℝ) ^ (20 * islandK n (i.val + 1)) := by
      apply (div_le_iff₀ hμr).2
      exact_mod_cast hbound
    _ ≤ Real.exp (20 * (islandK n (i.val + 1) : ℝ)) :=
      mass_exp_bound _

end HeatKernelQI

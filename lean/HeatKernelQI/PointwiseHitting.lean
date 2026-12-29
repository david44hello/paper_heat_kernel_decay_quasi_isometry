-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatKernelQI.Defs

/-!
# Hitting-Probability Lemmas for Theorem 1.1 (§2.3–2.4: `lem:sym`, `lem:block`, `lem:rate`, `lem:small`)
-/

@[expose] public section

open scoped BigOperators Topology

namespace HeatKernelQI

private lemma hitting_inv_mul_le {c x y : ℝ} (hc : 0 < c) :
    c⁻¹ * x ≤ y ↔ x ≤ c * y := by
  rw [mul_comm c⁻¹, ← div_eq_mul_inv, div_le_iff₀ hc, mul_comm y]

/-- **Lemma 2.2 (`lem:sym`):** From Green-function symmetry and uniform local comparability,
there exists `C > 0` such that `C⁻¹ * F 1 k ≤ F k 1 ≤ C * F 1 k` for all `k ≥ 2`. -/
theorem lem_sym (D : HittingSymmetryData) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → C⁻¹ * D.F 1 k ≤ D.F k 1 ∧ D.F k 1 ≤ C * D.F 1 k := by
  have hc := D.hCG_pos
  have hc2 : 0 < D.C_G ^ 2 := pow_pos hc _
  have aux : ∀ {x y : ℝ}, D.C_G⁻¹ * x ≤ D.C_G * y → x ≤ D.C_G ^ 2 * y := by
    intro x y h
    rw [pow_two, mul_assoc]
    exact (hitting_inv_mul_le hc).mp h
  refine ⟨D.C_G ^ 2, hc2, ?_⟩
  intro k hk
  constructor
  · apply (hitting_inv_mul_le hc2).mpr
    apply aux
    calc
      D.C_G⁻¹ * D.F 1 k ≤ D.G_1k k := D.G_1k_lo k hk
      _ = D.G_k1 k := D.green_symm k hk
      _ ≤ D.C_G * D.F k 1 := D.G_k1_hi k hk
  · apply aux
    calc
      D.C_G⁻¹ * D.F k 1 ≤ D.G_k1 k := D.G_k1_lo k hk
      _ = D.G_1k k := (D.green_symm k hk).symm
      _ ≤ D.C_G * D.F 1 k := D.G_1k_hi k hk

private lemma hitting_super_repeat (u : ℕ → ℝ)
    (hu : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → u m + u n ≤ u (m + n))
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (k : ℝ) * u m ≤ u (k * m) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk' : 1 ≤ k
    · have hkm : 1 ≤ k * m := Nat.mul_pos hk' hm
      rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add (ih hk') le_rfl).trans (hu (k * m) m hkm hm)
    · have he : k = 0 := by omega
      subst k
      simp

private lemma hitting_log_compare {θ : ℝ} (S : PointwiseHittingSystem θ)
    (b : Bool) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    -Real.log (S.Fhom b m) / (m : ℝ) ≤ -Real.log (S.fhom b n) / (n : ℝ) := by
  have hF : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      -Real.log (S.Fhom b i) + -Real.log (S.Fhom b j) ≤
        -Real.log (S.Fhom b (i + j)) := by
    intro i j hi hj
    have h := Real.log_le_log (S.Fhom_pos b (i + j) (by omega))
      (S.Fhom_submult b i j hi hj)
    rw [Real.log_mul (S.Fhom_pos b i hi).ne' (S.Fhom_pos b j hj).ne'] at h
    linarith
  have hf : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      Real.log (S.fhom b i) + Real.log (S.fhom b j) ≤
        Real.log (S.fhom b (i + j)) := by
    intro i j hi hj
    have h := Real.log_le_log
      (mul_pos (S.fhom_pos b i hi) (S.fhom_pos b j hj))
      (S.fhom_supermult b i j hi hj)
    rw [Real.log_mul (S.fhom_pos b i hi).ne' (S.fhom_pos b j hj).ne'] at h
    exact h
  have h₁ := hitting_super_repeat (fun i => -Real.log (S.Fhom b i)) hF m n hm hn
  have h₂ := hitting_super_repeat (fun i => Real.log (S.fhom b i)) hf n m hn hm
  have hnm : 1 ≤ n * m := Nat.mul_pos hn hm
  have h₃ := Real.log_le_log (S.fhom_pos b (n * m) hnm)
    (S.fhom_le_Fhom b (n * m) hnm)
  rw [Nat.mul_comm m n] at h₂
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_div_iff₀ hm' hn').mpr
  linarith only [h₁, h₂, h₃]

private lemma hitting_hom_estimates {θ : ℝ} (S : PointwiseHittingSystem θ)
    (b : Bool) :
    0 < homDecayRate (S.Fhom b) ∧
      ∀ n : ℕ, 1 ≤ n →
        S.fhom b n ≤ Real.exp (-(homDecayRate (S.Fhom b)) * (n : ℝ)) ∧
        Real.exp (-(homDecayRate (S.Fhom b)) * (n : ℝ)) ≤ S.Fhom b n ∧
        S.Fhom b n ≤ S.H * Real.exp (-(homDecayRate (S.Fhom b)) * (n : ℝ)) := by
  let f : {m : ℕ // 1 ≤ m} → ℝ :=
    fun m => -Real.log (S.Fhom b m.1) / (m.1 : ℝ)
  haveI : Nonempty {m : ℕ // 1 ≤ m} := ⟨⟨1, le_rfl⟩⟩
  have hbd : BddAbove (Set.range f) := by
    refine ⟨-Real.log (S.fhom b 1) / ((1 : ℕ) : ℝ), ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hitting_log_compare S b m.1 1 m.2 le_rfl
  have hlo (n : ℕ) (hn : 1 ≤ n) :
      -Real.log (S.Fhom b n) / (n : ℝ) ≤ homDecayRate (S.Fhom b) := by
    exact le_ciSup hbd (⟨n, hn⟩ : {m : ℕ // 1 ≤ m})
  have hhi (n : ℕ) (hn : 1 ≤ n) :
      homDecayRate (S.Fhom b) ≤ -Real.log (S.fhom b n) / (n : ℝ) := by
    change (⨆ i, f i) ≤ _
    exact ciSup_le fun m => hitting_log_compare S b m.1 n m.2 hn
  constructor
  · have hlt : S.Fhom b 1 < 1 :=
      (S.Fhom_one_le b).trans_lt (by linarith [S.hη_pos])
    have hneg := Real.log_neg (S.Fhom_pos b 1 le_rfl) hlt
    have h := hlo 1 le_rfl
    rw [Nat.cast_one, div_one] at h
    exact (neg_pos.mpr hneg).trans_le h
  · intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h₁ := (le_div_iff₀ hn').mp (hhi n hn)
    have h₂ := (div_le_iff₀ hn').mp (hlo n hn)
    have hf : S.fhom b n ≤ Real.exp (-(homDecayRate (S.Fhom b)) * (n : ℝ)) := by
      calc
        S.fhom b n = Real.exp (Real.log (S.fhom b n)) :=
          (Real.exp_log (S.fhom_pos b n hn)).symm
        _ ≤ Real.exp (-(homDecayRate (S.Fhom b)) * (n : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith only [h₁])
    have hF : Real.exp (-(homDecayRate (S.Fhom b)) * (n : ℝ)) ≤ S.Fhom b n := by
      calc
        Real.exp (-(homDecayRate (S.Fhom b)) * (n : ℝ)) ≤
            Real.exp (Real.log (S.Fhom b n)) :=
          Real.exp_le_exp.mpr (by linarith only [h₂])
        _ = S.Fhom b n := Real.exp_log (S.Fhom_pos b n hn)
    exact ⟨hf, hF, (S.Fhom_le_H b n hn).trans
      (mul_le_mul_of_nonneg_left hf (by linarith [S.hH_ge]))⟩

/-- **Lemma 2.3 (`lem:block`):** For each homogeneous chain `b : Bool` (`false` = `P^(1)`,
`true` = `P^(2)`), the Fekete rate `A_b = homDecayRate (S.Fhom b)` satisfies `0 < A_b`,
`f_b(n) ≤ exp(-A_b n) ≤ F_b(n) ≤ H exp(-A_b n)` for all `n ≥ 1`, and there is `C > 0` such that
on every pure block `j, ..., l - 1` of type `b`,
`C⁻¹ exp(-A_b (l - j)) ≤ fCirc j l ≤ F j l ≤ C exp(-A_b (l - j))` (and likewise backwards). -/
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
        S.F l j ≤ C * Real.exp (-(homDecayRate (S.Fhom b)) * ((l - j : ℕ) : ℝ)) := by
  have hh := hitting_hom_estimates S
  have hη := S.hη_pos
  have hH : 0 < S.H := by linarith [S.hH_ge]
  let c := S.η * S.H⁻¹ * S.η
  have hc : 0 < c := mul_pos (mul_pos hη (inv_pos.mpr hH)) hη
  have hcη : c ≤ S.η := by
    have h : S.η * S.H⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hH, one_mul]
      exact S.hη_lt.le.trans S.hH_ge
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h hη.le
  have upper {x y : ℝ} (h : c * x ≤ y) : x ≤ c⁻¹ * y := by
    calc
      x = c⁻¹ * (c * x) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * y := mul_le_mul_of_nonneg_left h (inv_pos.mpr hc).le
  refine ⟨hh, c⁻¹, inv_pos.mpr hc, ?_⟩
  intro b j l hj hjl hp
  rw [inv_inv]
  by_cases hlong : j + 2 ≤ l
  · have hd : 2 ≤ l - j := by omega
    let E := Real.exp (-(homDecayRate (S.Fhom b)) * ((l - j : ℕ) : ℝ))
    obtain ⟨hf, hF, _⟩ := (hh b).2 (l - j) (by omega)
    have hlow : c * E ≤ S.η * S.H⁻¹ * S.Ublock b (l - j) := by
      change S.η * S.H⁻¹ * S.η * E ≤ _
      rw [mul_assoc (S.η * S.H⁻¹) S.η E]
      apply mul_le_mul_of_nonneg_left _ (mul_pos hη (inv_pos.mpr hH)).le
      rw [mul_comm S.η E]
      exact (le_div_iff₀ hη).mp (hF.trans (S.hom_upper_U b (l - j) hd))
    have hhigh : S.Ublock b (l - j) / S.η ≤ c⁻¹ * E := by
      apply upper
      calc
        c * (S.Ublock b (l - j) / S.η) =
            S.η * S.H⁻¹ * S.Ublock b (l - j) := by
          dsimp only [c]
          rw [mul_assoc (S.η * S.H⁻¹) S.η,
            mul_comm S.η (S.Ublock b (l - j) / S.η), div_mul_cancel₀ _ hη.ne']
        _ ≤ S.fhom b (l - j) := S.hom_lower_U b (l - j) hd
        _ ≤ E := hf
    exact ⟨hlow.trans (S.block_lower_U b j l hj hlong hp),
      S.fCirc_le_F j l,
      (S.block_upper_U b j l hj hlong hp).trans hhigh,
      hlow.trans (S.block_bwd_lower_U b j l hj hlong hp),
      S.fCirc_le_F l j,
      (S.block_bwd_upper_U b j l hj hlong hp).trans hhigh⟩
  · have he : l = j + 1 := by omega
    subst l
    rw [show j + 1 - j = 1 by omega]
    let E := Real.exp (-(homDecayRate (S.Fhom b)) * ((1 : ℕ) : ℝ))
    obtain ⟨hf, hF, _⟩ := (hh b).2 1 le_rfl
    have hElo : S.η ≤ E := (S.fhom_one_ge b).trans hf
    have hEhi : E ≤ 1 := hF.trans ((S.Fhom_one_le b).trans (by linarith))
    have hlo : c * E ≤ S.η := by
      calc
        c * E ≤ c * 1 := mul_le_mul_of_nonneg_left hEhi hc.le
        _ ≤ S.η := by simpa only [mul_one] using hcη
    have hhi : 1 - S.η ≤ c⁻¹ * E := by
      apply upper
      calc
        c * (1 - S.η) ≤ c * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hc.le
        _ ≤ E := by simpa only [mul_one] using hcη.trans hElo
    exact ⟨hlo.trans (S.fCirc_step_fwd j hj),
      S.fCirc_le_F j (j + 1),
      (S.F_step_fwd j hj).trans hhi,
      hlo.trans (S.fCirc_step_bwd j hj),
      S.fCirc_le_F (j + 1) j,
      (S.F_step_bwd j hj).trans hhi⟩

private def HitBand {θ : ℝ} (S : PointwiseHittingSystem θ)
    (i j : ℕ) (x e : ℝ) : Prop :=
  (i = j → x - e ≤ 0 ∧ 0 ≤ x + e) ∧
  (i < j →
    Real.exp (x - e) ≤ S.fCirc i j ∧
    S.F i j ≤ Real.exp (x + e) ∧
    Real.exp (x - e) ≤ S.fCirc j i ∧
    S.F j i ≤ Real.exp (x + e))

private lemma hitBand_move {θ : ℝ} {S : PointwiseHittingSystem θ}
    {i j : ℕ} {x e y d : ℝ} (h : HitBand S i j x e)
    (hlo : y - d ≤ x - e) (hhi : x + e ≤ y + d) :
    HitBand S i j y d := by
  constructor
  · intro he
    exact ⟨hlo.trans (h.1 he).1, (h.1 he).2.trans hhi⟩
  · intro hij
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2 hij
    exact ⟨(Real.exp_le_exp.mpr hlo).trans h₁,
      h₂.trans (Real.exp_le_exp.mpr hhi),
      (Real.exp_le_exp.mpr hlo).trans h₃,
      h₄.trans (Real.exp_le_exp.mpr hhi)⟩

private lemma hitBand_join {θ : ℝ} {S : PointwiseHittingSystem θ}
    {i j k : ℕ} {x e y d : ℝ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k)
    (u : HitBand S i j x e) (v : HitBand S j k y d) :
    HitBand S i k (x + y) (e + d) := by
  rcases hij.eq_or_lt with he | hij'
  · subst j
    obtain ⟨h₁, h₂⟩ := u.1 rfl
    apply hitBand_move v <;> linarith only [h₁, h₂]
  rcases hjk.eq_or_lt with he | hjk'
  · subst k
    obtain ⟨h₁, h₂⟩ := v.1 rfl
    apply hitBand_move u <;> linarith only [h₁, h₂]
  refine ⟨fun he => by omega, ?_⟩
  intro _
  obtain ⟨u₁, u₂, u₃, u₄⟩ := u.2 hij'
  obtain ⟨v₁, v₂, v₃, v₄⟩ := v.2 hjk'
  rw [show x + y - (e + d) = (x - e) + (y - d) by ring,
    show x + y + (e + d) = (x + e) + (y + d) by ring,
    Real.exp_add (x - e) (y - d), Real.exp_add (x + e) (y + d)]
  have hb₁ := S.fCirc_mult_bwd i j k hi hij' hjk'
  have hb₂ := S.F_mult_bwd i j k hi hij' hjk'
  rw [mul_comm (S.fCirc k j) (S.fCirc j i)] at hb₁
  rw [mul_comm (S.F k j) (S.F j i)] at hb₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul u₁ v₁ (Real.exp_pos _).le (S.fCirc_nonneg i j)).trans
      (S.fCirc_mult_fwd i j k hi hij' hjk')
  · exact (S.F_mult_fwd i j k hi hij' hjk').trans
      (mul_le_mul u₂ v₂ (S.F_nonneg j k) (Real.exp_pos _).le)
  · exact (mul_le_mul u₃ v₃ (Real.exp_pos _).le (S.fCirc_nonneg j i)).trans hb₁
  · exact hb₂.trans (mul_le_mul u₄ v₄ (S.F_nonneg k j) (Real.exp_pos _).le)

private lemma hitBand_step {θ : ℝ} (S : PointwiseHittingSystem θ)
    (i : ℕ) (hi : 1 ≤ i) :
    HitBand S i (i + 1) 0 (-Real.log S.η) := by
  have hη := S.hη_pos
  have hB : 0 < -Real.log S.η := neg_pos.mpr (Real.log_neg hη S.hη_lt)
  have hlow : Real.exp (0 - -Real.log S.η) = S.η := by
    rw [sub_neg_eq_add, zero_add, Real.exp_log hη]
  have hhigh : 1 - S.η ≤ Real.exp (0 + -Real.log S.η) := by
    calc
      1 - S.η ≤ 1 := by linarith
      _ = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (0 + -Real.log S.η) := Real.exp_le_exp.mpr (by linarith)
  refine ⟨fun he => by omega, ?_⟩
  intro _
  rw [hlow]
  exact ⟨S.fCirc_step_fwd i hi, (S.F_step_fwd i hi).trans hhigh,
    S.fCirc_step_bwd i hi, (S.F_step_bwd i hi).trans hhigh⟩

private lemma hitBand_rough {θ : ℝ} (S : PointwiseHittingSystem θ)
    (i : ℕ) (hi : 1 ≤ i) (n : ℕ) :
    HitBand S i (i + n) 0 (-Real.log S.η * (n : ℝ)) := by
  induction n with
  | zero =>
    simp [HitBand]
  | succ n ih =>
    have h := hitBand_join hi (show i ≤ i + n by omega)
      (show i + n ≤ i + n + 1 by omega) ih
      (hitBand_step S (i + n) (by omega))
    rw [Nat.cast_succ, mul_add, mul_one]
    simpa only [zero_add, Nat.add_assoc] using h

private def PureBands {θ : ℝ} (S : PointwiseHittingSystem θ)
    (v : Bool → ℝ) (L : ℝ) : Prop :=
  ∀ (b : Bool) (i j : ℕ), 1 ≤ i → i ≤ j →
    (∀ m, i ≤ m → m < j → pieceKind θ m = if b then .P2 else .P1) →
    HitBand S i j (-v b * ((j : ℝ) - (i : ℝ))) L

private lemma hitting_pure_bands {θ : ℝ} (S : PointwiseHittingSystem θ) :
    ∃ L : ℝ, 0 ≤ L ∧
      PureBands S (fun b => homDecayRate (S.Fhom b)) L := by
  obtain ⟨C, hC, hb⟩ := (lem_block S).2
  refine ⟨|Real.log C|, abs_nonneg _, ?_⟩
  intro b i j hi hij hp
  rcases hij.eq_or_lt with he | hlt
  · subst j
    refine ⟨?_, fun h => by omega⟩
    intro _
    rw [sub_self, mul_zero]
    constructor <;> linarith [abs_nonneg (Real.log C)]
  · obtain ⟨h₁, _, h₂, h₃, _, h₄⟩ := hb b i j hi hlt hp
    rw [Nat.cast_sub hij] at h₁ h₂ h₃ h₄
    have hminus (x : ℝ) :
        Real.exp (x - Real.log C) = C⁻¹ * Real.exp x := by
      rw [sub_eq_add_neg, add_comm x, Real.exp_add, Real.exp_neg, Real.exp_log hC]
    have hplus (x : ℝ) :
        Real.exp (x + Real.log C) = C * Real.exp x := by
      rw [add_comm x, Real.exp_add, Real.exp_log hC]
    have h : HitBand S i j
        (-(homDecayRate (S.Fhom b)) * ((j : ℝ) - (i : ℝ))) (Real.log C) := by
      refine ⟨fun he => by omega, ?_⟩
      intro _
      rw [hminus, hplus]
      exact ⟨h₁, h₂, h₃, h₄⟩
    apply hitBand_move h <;> linarith [le_abs_self (Real.log C)]

private lemma hitting_shell_kind {θ : ℝ} {r m : ℕ}
    (hr : 1 ≤ r) (hm : r * r + 1 ≤ m) (hm' : m < (r + 1) * (r + 1)) :
    pieceKind θ m =
      if ((m - r * r : ℕ) : ℝ) ≤ 2 * θ * (r : ℝ) then .P2 else .P1 := by
  have hrr : 1 ≤ r * r := Nat.mul_pos hr hr
  have hs₁ : r ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
  have hs₂ : ¬r + 1 ≤ Nat.sqrt m := by
    intro h
    exact (Nat.not_le_of_lt hm') (Nat.le_sqrt.mp h)
  have hs : Nat.sqrt m = r := by omega
  have hm1 : m ≠ 1 := by omega
  have hne : r * r ≠ m := by omega
  simp [pieceKind, hs, hm1, hne]

private lemma hitting_shell_band {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (S : PointwiseHittingSystem θ) (v : Bool → ℝ) (L A D : ℝ)
    (hp : 0 ≤ v false) (hq : 0 ≤ v true) (ha : 0 ≤ A)
    (hA : A = (1 - θ) * v false + θ * v true)
    (hD : L + L + -Real.log S.η + v false + v true + 2 * A + 1 ≤ D)
    (hpure : PureBands S v L) (r : ℕ) (hr : 1 ≤ r) :
    HitBand S (r * r + 1) ((r + 1) * (r + 1) + 1)
      (-A * (2 * (r : ℝ) + 1)) D := by
  let t : ℕ := ⌊2 * θ * (r : ℝ)⌋₊
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have ht : (t : ℝ) ≤ 2 * θ * (r : ℝ) :=
    Nat.floor_le (by positivity)
  have ht' : 2 * θ * (r : ℝ) < (t : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have htr : (t : ℝ) ≤ 2 * (r : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hθ1 hr0
    linarith only [ht, h]
  have htN : t ≤ 2 * r := by exact_mod_cast htr
  have hs : (r + 1) * (r + 1) = r * r + 1 + 2 * r := by ring
  have hleft : r * r + 1 ≤ r * r + 1 + t := by omega
  have hright : r * r + 1 + t ≤ (r + 1) * (r + 1) := by omega
  have htwo := hpure true (r * r + 1) (r * r + 1 + t)
    (by omega) hleft (by
      intro m hm hm'
      rw [hitting_shell_kind hr hm (by omega)]
      have hmt : m - r * r ≤ t := by omega
      have hmt' : ((m - r * r : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmt
      simp [hmt'.trans ht])
  have hone := hpure false (r * r + 1 + t) ((r + 1) * (r + 1))
    (by omega) hright (by
      intro m hm hm'
      rw [hitting_shell_kind hr (show r * r + 1 ≤ m by omega) hm']
      have hmt : t + 1 ≤ m - r * r := by omega
      have hmt' : (t : ℝ) + 1 ≤ ((m - r * r : ℕ) : ℝ) := by exact_mod_cast hmt
      have hn : ¬((m - r * r : ℕ) : ℝ) ≤ 2 * θ * (r : ℝ) :=
        not_le.mpr (ht'.trans_le hmt')
      simp [hn])
  have h12 := hitBand_join (by omega) hleft hright htwo hone
  have h := hitBand_join (by omega)
    (show r * r + 1 ≤ (r + 1) * (r + 1) by omega)
    (show (r + 1) * (r + 1) ≤ (r + 1) * (r + 1) + 1 by omega)
    h12 (hitBand_step S ((r + 1) * (r + 1)) (by omega))
  have hz : ((r * r + 1 + t : ℕ) : ℝ) - ((r * r + 1 : ℕ) : ℝ) = (t : ℝ) := by
    push_cast
    ring
  have hw : (((r + 1) * (r + 1) : ℕ) : ℝ) - ((r * r + 1 + t : ℕ) : ℝ) =
      2 * (r : ℝ) - (t : ℝ) := by
    push_cast
    ring
  rw [hz, hw, add_zero] at h
  have hAr : A * (r : ℝ) =
      ((1 - θ) * v false + θ * v true) * (r : ℝ) := by rw [hA]
  have hp₁ := mul_le_mul_of_nonneg_left ht hp
  have hp₂ := mul_le_mul_of_nonneg_left ht'.le hp
  have hq₁ := mul_le_mul_of_nonneg_left ht hq
  have hq₂ := mul_le_mul_of_nonneg_left ht'.le hq
  apply hitBand_move h <;>
    linarith only [hD, hAr, hp₁, hp₂, hq₁, hq₂, hp, hq, ha]

private lemma hitting_square_band {θ : ℝ} (S : PointwiseHittingSystem θ)
    (A D : ℝ)
    (hbase : HitBand S 1 2 (-A * 2) D)
    (hshell : ∀ r : ℕ, 1 ≤ r →
      HitBand S (r * r + 1) ((r + 1) * (r + 1) + 1)
        (-A * (2 * (r : ℝ) + 1)) D)
    (r : ℕ) (hr : 1 ≤ r) :
    HitBand S 1 (r * r + 1)
      (-A * ((r : ℝ) * (r : ℝ) + 1)) (D * (r : ℝ)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr' : 1 ≤ r
    · have he : (r + 1) * (r + 1) = r * r + 1 + 2 * r := by ring
      have h := hitBand_join (show 1 ≤ (1 : ℕ) by omega)
        (show 1 ≤ r * r + 1 by omega)
        (show r * r + 1 ≤ (r + 1) * (r + 1) + 1 by omega)
        (ih hr') (hshell r hr')
      rw [Nat.cast_succ]
      apply hitBand_move h <;> apply le_of_eq <;> ring
    · have he : r = 0 := by omega
      subst r
      norm_num at hbase ⊢
      exact hbase

private lemma hitting_finish_band {θ : ℝ} (S : PointwiseHittingSystem θ)
    (A D : ℝ) (ha : 0 ≤ A) (hd : 0 < D)
    (hbase : HitBand S 1 2 (-A * 2) D)
    (hshell : ∀ r : ℕ, 1 ≤ r →
      HitBand S (r * r + 1) ((r + 1) * (r + 1) + 1)
        (-A * (2 * (r : ℝ) + 1)) D) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      HitBand S 1 k (-A * (k : ℝ)) (C * Real.sqrt (k : ℝ)) := by
  have hB : 0 < -Real.log S.η :=
    neg_pos.mpr (Real.log_neg S.hη_pos S.hη_lt)
  let C := D + 2 * (-Real.log S.η + A)
  have hC : 0 < C := by
    dsimp only [C]
    linarith only [hd, hB, ha]
  refine ⟨C, hC, ?_⟩
  intro k hk
  let r := Nat.sqrt (k - 1)
  have hr : 1 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hrk : r * r ≤ k - 1 :=
    Nat.le_sqrt.mp (show r ≤ Nat.sqrt (k - 1) from le_rfl)
  have hnext : k - 1 < (r + 1) * (r + 1) := by
    by_contra h
    have hh : r + 1 ≤ Nat.sqrt (k - 1) := Nat.le_sqrt.mpr (le_of_not_gt h)
    exact (Nat.not_succ_le_self r) hh
  have he : (r + 1) * (r + 1) = r * r + 1 + 2 * r := by ring
  let n := k - (r * r + 1)
  have hen : r * r + 1 + n = k := by
    dsimp only [n]
    omega
  have hn : n ≤ 2 * r := by
    dsimp only [n]
    omega
  have hn' : (n : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hn
  have hkn : (k : ℝ) = (r : ℝ) * (r : ℝ) + 1 + (n : ℝ) := by
    exact_mod_cast hen.symm
  have hroot : (r : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have hsq : (r : ℝ) * (r : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show r * r ≤ k by omega)
    have hsq' := Real.sq_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    have hs0 := Real.sqrt_nonneg (k : ℝ)
    by_contra h
    have ht : Real.sqrt (k : ℝ) < (r : ℝ) := lt_of_not_ge h
    have hprod := mul_pos (sub_pos.mpr ht)
      (show 0 < (r : ℝ) + Real.sqrt (k : ℝ) by linarith only [ht, hs0])
    nlinarith only [hprod, hsq, hsq']
  have hmain := hitting_square_band S A D hbase hshell r hr
  have htail := hitBand_rough S (r * r + 1) (by omega) n
  have h := hitBand_join (show 1 ≤ (1 : ℕ) by omega)
    (show 1 ≤ r * r + 1 by omega)
    (show r * r + 1 ≤ r * r + 1 + n by omega) hmain htail
  rw [hen, add_zero] at h
  have hnB := mul_le_mul_of_nonneg_left hn' hB.le
  have hnA := mul_le_mul_of_nonneg_left hn' ha
  have hnA0 := mul_nonneg ha (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hcost :
      D * (r : ℝ) + -Real.log S.η * (n : ℝ) + A * (n : ℝ) ≤
        C * Real.sqrt (k : ℝ) := by
    calc
      D * (r : ℝ) + -Real.log S.η * (n : ℝ) + A * (n : ℝ) ≤ C * (r : ℝ) := by
        dsimp only [C]
        linarith only [hnB, hnA]
      _ ≤ C * Real.sqrt (k : ℝ) := mul_le_mul_of_nonneg_left hroot hC.le
  have hAk : A * (k : ℝ) =
      A * ((r : ℝ) * (r : ℝ) + 1 + (n : ℝ)) := by rw [hkn]
  apply hitBand_move h <;> linarith only [hcost, hnA0, hAk]

/-- **Lemma 2.4 (`lem:rate`):** Let `A = (1 - θ) A₁ + θ A₂` for `θ ∈ [0, 1]`. Then there exists
`C > 0` such that for all `k ≥ 2`, each of `F(1, k)`, `F(k, 1)`, `fCirc(1, k)`, `fCirc(k, 1)` lies
between `exp(-A k - C √k)` and `exp(-A k + C √k)`. -/
theorem lem_rate {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (S : PointwiseHittingSystem θ) :
    let A₁ := homDecayRate (S.Fhom false)
    let A₂ := homDecayRate (S.Fhom true)
    let A := (1 - θ) * A₁ + θ * A₂
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      Real.exp (-A * (k : ℝ) - C * Real.sqrt (k : ℝ)) ≤ S.fCirc 1 k ∧
      S.F 1 k ≤ Real.exp (-A * (k : ℝ) + C * Real.sqrt (k : ℝ)) ∧
      Real.exp (-A * (k : ℝ) - C * Real.sqrt (k : ℝ)) ≤ S.fCirc k 1 ∧
      S.F k 1 ≤ Real.exp (-A * (k : ℝ) + C * Real.sqrt (k : ℝ)) := by
  let v : Bool → ℝ := fun b => homDecayRate (S.Fhom b)
  let A := (1 - θ) * v false + θ * v true
  have hp : 0 ≤ v false := (hitting_hom_estimates S false).1.le
  have hq : 0 ≤ v true := (hitting_hom_estimates S true).1.le
  have ha : 0 ≤ A :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hp) (mul_nonneg hθ0 hq)
  obtain ⟨L, hL, hpure⟩ := hitting_pure_bands S
  let D := L + L + -Real.log S.η + v false + v true + 2 * A + 1
  have hB : 0 < -Real.log S.η :=
    neg_pos.mpr (Real.log_neg S.hη_pos S.hη_lt)
  have hd : 0 < D := by
    dsimp only [D]
    linarith only [hL, hB, hp, hq, ha]
  have hbase : HitBand S 1 2 (-A * 2) D := by
    apply hitBand_move (hitBand_step S 1 le_rfl) <;>
      dsimp only [D] <;> linarith only [hL, hp, hq, ha]
  have hshell : ∀ r : ℕ, 1 ≤ r →
      HitBand S (r * r + 1) ((r + 1) * (r + 1) + 1)
        (-A * (2 * (r : ℝ) + 1)) D :=
    hitting_shell_band hθ0 hθ1 S v L A D hp hq ha rfl le_rfl hpure
  obtain ⟨C, hC, hfit⟩ := hitting_finish_band S A D ha hd hbase hshell
  refine ⟨C, hC, ?_⟩
  intro k hk
  exact (hfit k hk).2 (by omega)

/-- **Lemma 2.5 (`lem:small`):** In a `PointwiseSurfaceFamily`, for every `δ > 0` there exists
`ℓ > 0` such that `homDecayRate (Fam.Fhom1 ℓ) ≤ δ`, while `homDecayRate Fam.Fhom2 > 0` does not
depend on `ℓ`. -/
theorem lem_small (Fam : PointwiseSurfaceFamily) :
    0 < homDecayRate Fam.Fhom2 ∧
    Filter.Tendsto (fun ℓ : ℝ => homDecayRate (Fam.Fhom1 ℓ)) Filter.atTop (𝓝 0) := by
  constructor
  · let S := (Fam.decaySystem 1 2 0 (by norm_num) (by norm_num)
      le_rfl (by norm_num)).hit
    have he : S.Fhom true = Fam.Fhom2 := by
      funext n
      exact (Fam.hom2_eq 1 2 0 (by norm_num) (by norm_num)
        le_rfl (by norm_num) n).1
    have h := ((lem_block S).1 true).1
    rw [he] at h
    exact h
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    have hδ2 : 0 < δ / 2 := half_pos hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (Real.log 2 / (δ / 2)))
    have hN₁ : (1 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
    have hN' : 1 ≤ N := by exact_mod_cast hN₁
    have hNpos : (0 : ℝ) < N := by linarith only [hN₁]
    have hbound : Real.log 2 / (N : ℝ) ≤ δ / 2 := by
      have h : Real.log 2 / (δ / 2) ≤ (N : ℝ) := (le_max_right _ _).trans hN.le
      have h' := (div_le_iff₀ hδ2).mp h
      apply (div_le_iff₀ hNpos).mpr
      linarith only [h']
    obtain ⟨L₀, hL₀, hhit⟩ :=
      Fam.recurrence_hit N hN' (1 / 2) (by norm_num) (by norm_num)
    refine ⟨L₀, fun ℓ hℓge => ?_⟩
    have hℓ : 0 < ℓ := lt_of_lt_of_le hL₀ hℓge
    let S := (Fam.decaySystem ℓ 2 0 hℓ (by norm_num)
      le_rfl (by norm_num)).hit
    have heF : S.Fhom false = Fam.Fhom1 ℓ := by
      funext n
      exact (Fam.hom1_eq ℓ 2 0 hℓ (by norm_num)
        le_rfl (by norm_num) n).1
    have hef : S.fhom false N = Fam.fhom1 ℓ N :=
      (Fam.hom1_eq ℓ 2 0 hℓ (by norm_num) le_rfl (by norm_num) N).2
    have hpos : 0 < homDecayRate (Fam.Fhom1 ℓ) := by
      have h := ((lem_block S).1 false).1
      rw [heF] at h
      exact h
    have hf := (((lem_block S).1 false).2 N hN').1
    rw [heF, hef] at hf
    have he : (2 : ℝ)⁻¹ ≤
        Real.exp (-(homDecayRate (Fam.Fhom1 ℓ)) * (N : ℝ)) := by
      calc
        (2 : ℝ)⁻¹ = 1 - 1 / 2 := by norm_num
        _ ≤ Fam.fhom1 ℓ N := hhit ℓ hℓge
        _ ≤ Real.exp (-(homDecayRate (Fam.Fhom1 ℓ)) * (N : ℝ)) := hf
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) he
    rw [Real.log_inv, Real.log_exp] at hlog
    have hle : homDecayRate (Fam.Fhom1 ℓ) ≤ δ / 2 := by
      calc
        homDecayRate (Fam.Fhom1 ℓ) ≤ Real.log 2 / (N : ℝ) := by
          apply (le_div_iff₀ hNpos).mpr
          linarith only [hlog]
        _ ≤ δ / 2 := hbound
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    linarith only [hle, hδ]

end HeatKernelQI

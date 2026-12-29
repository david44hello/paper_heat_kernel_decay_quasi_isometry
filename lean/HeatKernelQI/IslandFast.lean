-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatKernelQI.Defs
public import HeatKernelQI.FiniteMarkov
public import HeatKernelQI.IslandMass

@[expose] public section

open scoped BigOperators

namespace HeatKernelQI

noncomputable section

set_option maxHeartbeats 1600000

private def fastCut {V : Type} [DecidableEq V] (M : Matrix V V ℝ)
    (p : V → Prop) [DecidablePred p] (a : ℝ) : Matrix V V ℝ :=
  Matrix.of fun x y =>
    if p x then (if p y then M x y else 0)
    else if x = y then -a else 0

private def fastLoss {V : Type} [Fintype V] (M : Matrix V V ℝ)
    (p : V → Prop) [DecidablePred p] (f : V → ℝ) (x : V) : ℝ :=
  if p x then ∑ y, if p y then 0 else M x y * f y else 0

private lemma fastCut_sum {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (p : V → Prop) [DecidablePred p] (a : ℝ)
    (f : V → ℝ) (x : V) :
    (∑ y, fastCut M p a x y * f y) + fastLoss M p f x =
      if p x then ∑ y, M x y * f y else -a * f x := by
  by_cases hx : p x
  · simp only [fastCut, fastLoss, Matrix.of_apply, if_pos hx]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : p y <;> simp [hy]
  · simp [fastCut, fastLoss, hx, ite_mul]

private lemma fastLoss_nonneg {V : Type} [Fintype V]
    (M : Matrix V V ℝ) (p : V → Prop) [DecidablePred p]
    (hoff : ∀ x y, x ≠ y → 0 ≤ M x y)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (x : V) :
    0 ≤ fastLoss M p f x := by
  unfold fastLoss
  split
  · rename_i hx
    apply Finset.sum_nonneg
    intro y _
    split
    · exact le_rfl
    · rename_i hy
      exact mul_nonneg (hoff x y (by rintro rfl; exact hy hx)) (hf y)
  · exact le_rfl

private lemma fastExp_cont {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (x y : V) :
    Continuous (fun s : ℝ => matExp (s • M) x y) := by
  exact continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_matExp_smul M s x y).1.continuousAt

private lemma fastComparison {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (μ : V → ℝ)
    (hμ : ∀ x, 0 < μ x)
    (hoff : ∀ x y, x ≠ y → 0 ≤ M x y)
    (hrow : ∀ x, ∑ y, M x y = 0)
    (hrev : ∀ x y, μ x * M x y = μ y * M y x)
    (p : V → Prop) [DecidablePred p]
    (a N : ℝ) (ha : 0 ≤ a) (hN : 0 ≤ N)
    (h φ : V → ℝ)
    (hh : ∀ y, 0 ≤ h y)
    (hhp : ∀ y, p y → 0 < h y)
    (hφ : ∀ y, 0 ≤ φ y)
    (hdec : ∀ y, p y → ∑ w, M y w * h w ≤ -a * h y)
    (hsup : ∀ y, p y → ∑ w, M y w * φ w ≤ 0)
    (hbd : ∀ y, ¬p y → N ≤ φ y * μ y)
    (x : V) (hx : p x) (t : ℝ) (ht : 0 ≤ t) :
    matExp (t • M) x x * N ≤ Real.exp (-a * t) * N + φ x * μ x := by
  let B := fastCut M p a
  let r := fastLoss M p φ
  have hBo : ∀ y w, y ≠ w → 0 ≤ B y w := by
    intro y w hyw
    by_cases hy : p y <;> by_cases hw : p w <;>
      simp [B, fastCut, hy, hw, hyw, hoff y w hyw]
  have hBr : ∀ y, ∑ w, B y w ≤ 0 := by
    intro y
    have he := fastCut_sum M p a (fun _ => 1) y
    have hn := fastLoss_nonneg M p hoff (fun _ => 1) (fun _ => zero_le_one) y
    by_cases hy : p y
    · simp only [hy, if_true, mul_one, hrow] at he
      change (∑ w, fastCut M p a y w) ≤ 0
      linarith
    · simp only [hy, if_false, mul_one] at he
      change (∑ w, fastCut M p a y w) ≤ 0
      linarith
  have hBrev : ∀ y w, μ y * B y w = μ w * B w y := by
    intro y w
    by_cases he : y = w
    · subst w
      rfl
    · by_cases hy : p y <;> by_cases hw : p w <;>
        simp [B, fastCut, hy, hw, he, Ne.symm he, hrev y w]
  let g : V → ℝ := fun y => if p y then h y else 1
  have hg : ∀ y, 0 < g y := by
    intro y
    by_cases hy : p y
    · simpa [g, hy] using hhp y hy
    · simp [g, hy]
  have hgdec : ∀ y, ∑ w, B y w * g w ≤ -a * g y := by
    intro y
    by_cases hy : p y
    · have he := fastCut_sum M p a h y
      rw [if_pos hy] at he
      have hn := fastLoss_nonneg M p hoff h hh y
      have heq : (∑ w, B y w * g w) = ∑ w, fastCut M p a y w * h w := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : p w <;> simp [B, fastCut, g, hy, hw]
      rw [heq, show g y = h y by simp [g, hy]]
      linarith [hdec y hy]
    · simp [B, fastCut, hy, ite_mul]
  have hd := matExp_diag_le_exp_of_superharmonic B μ g a hμ hBo hBr hBrev
    hg ha hgdec t ht x
  have hr : ∀ y, 0 ≤ r y := fastLoss_nonneg M p hoff φ hφ
  have hrs : ∀ y, (∑ w, B y w * φ w) + r y ≤ 0 := by
    intro y
    change (∑ w, fastCut M p a y w * φ w) + fastLoss M p φ y ≤ 0
    rw [fastCut_sum]
    split
    · rename_i hy
      exact hsup y hy
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hφ y)
  have hi := matExp_exit_integral_le_of_superharmonic B r φ hBo hr hφ hrs t ht x
  have hsupport : ∀ u : ℝ, ∀ w, ¬p w → matExp (u • B) x w = 0 := by
    intro u w hw
    let ν : V → ℝ := fun y => if p y then μ y else 0
    have hv : ∀ y z, ν y * B y z = ν z * B z y := by
      intro y z
      by_cases hy : p y <;> by_cases hz : p z
      · simpa [ν, hy, hz] using hBrev y z
      · simp [ν, B, fastCut, hy, hz]
      · simp [ν, B, fastCut, hy, hz]
      · simp [ν, hy, hz]
    have he := matExp_reversible B ν hv u x w
    simp only [ν, if_pos hx, if_neg hw, zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (ne_of_gt (hμ x))
  have htail : ∀ s : ℝ, 0 ≤ s → ∀ y, ¬p y →
      matExp (s • M) y x * N ≤ φ y * μ x := by
    intro s hs y hy
    have hnon := matExp_nonneg_of_offdiag M hoff s hs
    have hle : matExp (s • M) x y ≤ 1 := by
      calc
        _ ≤ ∑ w, matExp (s • M) x w :=
          Finset.single_le_sum (fun w _ => hnon x w) (Finset.mem_univ y)
        _ = 1 := matExp_row_sum_eq_one M hrow s x
    calc
      _ ≤ matExp (s • M) y x * (φ y * μ y) :=
        mul_le_mul_of_nonneg_left (hbd y hy) (hnon y x)
      _ = φ y * (μ y * matExp (s • M) y x) := by ring
      _ = φ y * (μ x * matExp (s • M) x y) := by
        rw [matExp_reversible M μ hrev s y x]
      _ ≤ φ y * (μ x * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hle (hμ x).le) (hφ y)
      _ = φ y * μ x := by ring
  have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) t,
      (matExp (u • B) * (M - B) * matExp ((t - u) • M)) x x * N ≤
        (∑ w, matExp (u • B) x w * r w) * μ x := by
    intro u hu
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro w _
    by_cases hw : p w
    · rw [mul_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (matExp_nonneg_of_offdiag B hBo u hu.1 x w)
      rw [Matrix.mul_apply]
      change (∑ y, (M - B) w y * matExp ((t - u) • M) y x) * N ≤
        fastLoss M p φ w * μ x
      rw [fastLoss, if_pos hw, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : p y
      · simp [B, fastCut, hw, hy]
      · have hwy : w ≠ y := by rintro rfl; exact hy hw
        have he := mul_le_mul_of_nonneg_left
          (htail (t - u) (sub_nonneg.mpr hu.2) y hy) (hoff w y hwy)
        simpa only [B, fastCut, Matrix.sub_apply, Matrix.of_apply, if_pos hw,
          if_neg hy, sub_zero, mul_assoc] using he
    · simp [hsupport u w hw]
  have hInt :
      (matExp (t • M) x x - matExp (t • B) x x) * N ≤ φ x * μ x := by
    rw [matExp_duhamel, ← intervalIntegral.integral_mul_const]
    calc
      _ ≤ ∫ u in (0 : ℝ)..t, (∑ w, matExp (u • B) x w * r w) * μ x := by
        apply intervalIntegral.integral_mono_on ht
        · apply Continuous.intervalIntegrable
          simp only [Matrix.mul_apply]
          apply Continuous.mul _ continuous_const
          apply continuous_finsetSum
          intro i _
          apply Continuous.mul
          · apply continuous_finsetSum
            intro j _
            exact (fastExp_cont B x j).mul continuous_const
          · exact (fastExp_cont M i x).comp (continuous_const.sub continuous_id)
        · apply Continuous.intervalIntegrable
          apply Continuous.mul _ continuous_const
          apply continuous_finsetSum
          intro i _
          exact (fastExp_cont B x i).mul continuous_const
        · exact hpoint
      _ ≤ φ x * μ x := by
        rw [intervalIntegral.integral_mul_const]
        exact mul_le_mul_of_nonneg_right hi (hμ x).le
  linarith [mul_le_mul_of_nonneg_right hd hN]

private abbrev fastIndex {n : ℕ} (c : IslandCell n) : ℕ := c.1.1 + 1

private abbrev fastLevel {n : ℕ} (c : IslandCell n) : ℕ := c.2.1.1

private abbrev fastDigit {n : ℕ} (c : IslandCell n) : ℕ := c.2.2.1

private def fastBase {n : ℕ} (c : IslandCell n) : ℝ :=
  (islandA n (fastIndex c) : ℝ) *
    (Nat.choose (fastLevel c) (fastDigit c) : ℝ) * 16 ^ fastLevel c

private def fastTheta {n : ℕ} (c : IslandCell n) : ℝ :=
  islandTheta n (fastIndex c)

private def fastMu (n : ℕ) (z : IslandState n) : ℝ :=
  islandMass n z

private lemma fastARev_pos (n : ℕ) (hn : 2 ≤ n) (d : ℕ) :
    0 < islandARev n d := by
  induction d with
  | zero => simp [islandARev]
  | succ d ih =>
    rw [islandARev]
    have hn' : 0 < n := by omega
    positivity

private lemma fastA_pos (n : ℕ) (hn : 2 ≤ n) (i : ℕ) :
    0 < islandA n i :=
  fastARev_pos n hn _

private lemma fastTheta_pos {n : ℕ} (c : IslandCell n) :
    0 < fastTheta c := by
  unfold fastTheta islandTheta
  positivity

private lemma fastBase_pos {n : ℕ} (hn : 2 ≤ n) (c : IslandCell n) :
    0 < fastBase c := by
  have ha := fastA_pos n hn (fastIndex c)
  have hc : 0 < Nat.choose (fastLevel c) (fastDigit c) :=
    Nat.choose_pos (Nat.le_of_lt_succ c.2.2.2)
  unfold fastBase
  positivity

private lemma fastMass_eq {n : ℕ} (c : IslandCell n) :
    fastMu n (.cell c) = fastTheta c * fastBase c := by
  simp only [fastMu, islandMass, islandCellMass, fastTheta, fastBase,
    fastIndex, fastLevel, fastDigit, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma fastIMass_pos (n : ℕ) (hn : 2 ≤ n) : 0 < islandIMass n := by
  let c : IslandCell n := ⟨⟨0, by omega⟩, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩⟩
  have hc : 0 < islandCellMass n c := by
    have h : 0 < fastMu n (.cell c) := by
      rw [fastMass_eq]
      exact mul_pos (fastTheta_pos c) (fastBase_pos hn c)
    change 0 < (islandCellMass n c : ℝ) at h
    exact_mod_cast h
  exact lt_of_lt_of_le hc
    (Finset.single_le_sum (f := islandCellMass n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c))

private lemma fastMu_pos (n : ℕ) (hn : 2 ≤ n) (z : IslandState n) :
    0 < fastMu n z := by
  cases z with
  | omega =>
    have hi := fastIMass_pos n hn
    have hn' : 0 < n := by omega
    simp only [fastMu, islandMass]
    positivity
  | cell c =>
    rw [fastMass_eq]
    exact mul_pos (fastTheta_pos c) (fastBase_pos hn c)

private lemma fastTotal_pos (n : ℕ) (hn : 2 ≤ n) :
    0 < (islandTotalMass n : ℝ) := by
  have hi := fastIMass_pos n hn
  unfold islandTotalMass
  positivity

private lemma fastOmega_mass (n : ℕ) (hn : 2 ≤ n) :
    (islandTotalMass n : ℝ) ≤ 2 * fastMu n .omega := by
  have h : islandTotalMass n ≤ 2 * islandMass n .omega := by
    simp only [islandTotalMass, islandMass]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold fastMu
  exact_mod_cast h

private lemma fastOrigin_le {n : ℕ} (c : IslandCell n) :
    fastMu n (islandOrigin n c.1) ≤ fastMu n (.cell c) := by
  have hc : 1 ≤ Nat.choose (fastLevel c) (fastDigit c) :=
    Nat.choose_pos (Nat.le_of_lt_succ c.2.2.2)
  have hp : 1 ≤ (16 : ℕ) ^ fastLevel c := by
    change 0 < (16 : ℕ) ^ fastLevel c
    positivity
  have he : islandMass n (islandOrigin n c.1) ≤ islandMass n (.cell c) := by
    simp only [islandOrigin, islandMass, islandCellMass, Nat.choose_zero_right,
      pow_zero, mul_one]
    exact le_trans (Nat.le_mul_of_pos_right _ hc) (Nat.le_mul_of_pos_right _ hp)
  unfold fastMu
  exact_mod_cast he

private lemma fastCell_mass_bound {n : ℕ} (hn : 2 ≤ n)
    (C : ℝ)
    (hm : ∀ i : Fin n, (islandTotalMass n : ℝ) /
      (islandMass n (islandOrigin n i) : ℝ) ≤
      Real.exp (C * (islandK n (i.1 + 1) : ℝ)))
    (c : IslandCell n) :
    (islandTotalMass n : ℝ) ≤
      Real.exp (C * (islandK n (fastIndex c) : ℝ)) * fastMu n (.cell c) := by
  have h := (div_le_iff₀ (fastMu_pos n hn (islandOrigin n c.1))).mp (hm c.1)
  exact h.trans (mul_le_mul_of_nonneg_left (fastOrigin_le c) (Real.exp_pos _).le)

private def fastLeft {n : ℕ} (c : IslandCell n)
    (h : fastLevel c < islandK n (fastIndex c)) : IslandCell n :=
  ⟨c.1, ⟨fastLevel c + 1, Nat.succ_lt_succ h⟩,
    ⟨fastDigit c + 1, Nat.succ_lt_succ c.2.2.2⟩⟩

private def fastRight {n : ℕ} (c : IslandCell n)
    (h : fastLevel c < islandK n (fastIndex c)) : IslandCell n :=
  ⟨c.1, ⟨fastLevel c + 1, Nat.succ_lt_succ h⟩,
    ⟨fastDigit c, Nat.lt_succ_of_lt c.2.2.2⟩⟩

private def fastTarget {n : ℕ} (c : IslandCell n) : IslandState n :=
  if isGoodEnd n c.1 (fastDigit c) then .omega
  else if _h : 0 < c.1.1 then
    islandOrigin n ⟨c.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.1.2⟩
  else .omega

private lemma fastTarget_cases {n : ℕ} (c : IslandCell n) :
    fastTarget c = .omega ∨
      ∃ d : IslandCell n, fastTarget c = .cell d ∧
        fastIndex c = fastIndex d + 1 ∧ fastLevel d = 0 ∧
        7 * islandK n (fastIndex c) < 12 * fastDigit c := by
  unfold fastTarget
  split
  · exact Or.inl rfl
  · rename_i h
    split
    · rename_i hi
      have hh : ¬(c.1.1 = 0 ∨
          12 * fastDigit c ≤ 7 * islandK n (fastIndex c)) := by
        simpa only [isGoodEnd, decide_eq_true_eq, fastIndex] using h
      let j : Fin n := ⟨c.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.1.2⟩
      let d : IslandCell n := ⟨j, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩⟩
      refine Or.inr ⟨d, rfl, ?_, rfl, ?_⟩
      · simp only [fastIndex, d, j]
        omega
      · omega
    · exact Or.inl rfl

private lemma fastFwd_eq {n : ℕ} (c : IslandCell n) (z : IslandState n) :
    islandFwdCond n false c z =
      if h : fastLevel c < islandK n (fastIndex c) then
        (if z = .cell (fastLeft c h) then 2 * fastBase c else 0) +
        (if z = .cell (fastRight c h) then 2 * fastBase c else 0)
      else if z = fastTarget c then 4 * fastBase c else 0 := by
  rfl

private lemma fastFwd_nonneg {n : ℕ} (c : IslandCell n) (z : IslandState n) :
    0 ≤ islandFwdCond n false c z := by
  rw [fastFwd_eq]
  have hb : 0 ≤ fastBase c := by unfold fastBase; positivity
  split_ifs <;> positivity

private def fastDirected {n : ℕ} (x y : IslandState n) : ℝ :=
  match x with
  | .omega => 0
  | .cell c => islandFwdCond n false c y

private lemma fastDirected_nonneg {n : ℕ} (x y : IslandState n) :
    0 ≤ fastDirected x y := by
  cases x with
  | omega => exact le_rfl
  | cell c => exact fastFwd_nonneg c y

private lemma fastCond_eq {n : ℕ} (x y : IslandState n) :
    islandCond n false x y =
      if x = y then 0 else fastDirected x y + fastDirected y x := by
  rfl

private lemma fastOff (n : ℕ) (x y : IslandState n) (h : x ≠ y) :
    0 ≤ islandGenerator n false x y := by
  simp only [islandGenerator, Matrix.of_apply, if_neg h, fastCond_eq]
  exact div_nonneg (add_nonneg (fastDirected_nonneg x y)
    (fastDirected_nonneg y x)) (Nat.cast_nonneg _)

private lemma fastRev (n : ℕ) (hn : 2 ≤ n) (x y : IslandState n) :
    fastMu n x * islandGenerator n false x y =
      fastMu n y * islandGenerator n false y x := by
  by_cases h : x = y
  · subst y
    rfl
  · have hx := (fastMu_pos n hn x).ne'
    have hy := (fastMu_pos n hn y).ne'
    simp only [islandGenerator, Matrix.of_apply, if_neg h, if_neg (Ne.symm h),
      fastCond_eq]
    change fastMu n x * ((fastDirected x y + fastDirected y x) / fastMu n x) =
      fastMu n y * ((fastDirected y x + fastDirected x y) / fastMu n y)
    rw [mul_comm (fastMu n x), mul_comm (fastMu n y),
      div_mul_cancel₀ _ hx, div_mul_cancel₀ _ hy, add_comm]

private lemma fastFlux {n : ℕ} (x : IslandState n) (f : IslandState n → ℝ) :
    (∑ y, islandGenerator n false x y * f y) =
      (∑ y, islandCond n false x y * (f y - f x)) / fastMu n x := by
  have he (y : IslandState n) :
      islandGenerator n false x y * f y =
        (islandCond n false x y * f y -
          (if y = x then (∑ w, islandCond n false x w) * f x else 0)) /
          fastMu n x := by
    by_cases h : x = y
    · subst y
      have hz : islandCond n false x x = 0 := by simp [islandCond]
      simp only [islandGenerator, Matrix.of_apply, if_true, hz, zero_mul,
        zero_sub, fastMu]
      ring
    · simp only [islandGenerator, Matrix.of_apply, if_neg h,
        if_neg (Ne.symm h), sub_zero, fastMu]
      ring
  simp_rw [he]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]

private lemma fastRow (n : ℕ) (x : IslandState n) :
    ∑ y, islandGenerator n false x y = 0 := by
  simpa using fastFlux x (fun _ => 1)

private lemma fastState_sum {n : ℕ} (f : IslandState n → ℝ) :
    ∑ z, f z = f .omega + ∑ c : IslandCell n, f (.cell c) := by
  let e : (Unit ⊕ IslandCell n) ≃ IslandState n :=
    { toFun := fun x => match x with
        | .inl _ => .omega
        | .inr c => .cell c
      invFun := fun x => match x with
        | .omega => .inl ()
        | .cell c => .inr c
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  calc
    _ = ∑ u : Unit ⊕ IslandCell n, f (e u) := by
      symm
      apply Fintype.sum_equiv e
      intro u
      rfl
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp [e]

private lemma fastCell_ext {n : ℕ} {a c : IslandCell n}
    (hi : fastIndex a = fastIndex c)
    (hk : fastLevel a = fastLevel c)
    (hl : fastDigit a = fastDigit c) : a = c := by
  rcases a with ⟨⟨i, hi'⟩, ⟨k, hk'⟩, ⟨l, hl'⟩⟩
  rcases c with ⟨⟨j, hj'⟩, ⟨m, hm'⟩, ⟨r, hr'⟩⟩
  change i + 1 = j + 1 at hi
  change k = m at hk
  change l = r at hl
  have hij : i = j := by omega
  subst j
  subst m
  subst r
  rfl

private lemma fastEdge {n : ℕ} (a c : IslandCell n)
    (hne : islandFwdCond n false a (.cell c) ≠ 0) :
    (fastIndex a = fastIndex c ∧ fastLevel c = fastLevel a + 1 ∧
      (fastDigit c = fastDigit a + 1 ∨ fastDigit c = fastDigit a) ∧
      islandFwdCond n false a (.cell c) = 2 * fastBase a) ∨
    (fastIndex a = fastIndex c + 1 ∧ fastLevel c = 0 ∧
      fastLevel a = islandK n (fastIndex a) ∧
      islandFwdCond n false a (.cell c) = 4 * fastBase a) := by
  by_cases hk : fastLevel a < islandK n (fastIndex a)
  · have hdiff : IslandState.cell (fastLeft a hk) ≠
        IslandState.cell (fastRight a hk) := by
      intro h
      have he := congrArg fastDigit (IslandState.cell.inj h)
      change fastDigit a + 1 = fastDigit a at he
      omega
    by_cases hl : IslandState.cell c = IslandState.cell (fastLeft a hk)
    · have he := IslandState.cell.inj hl
      subst c
      refine Or.inl ⟨rfl, rfl, Or.inl rfl, ?_⟩
      rw [fastFwd_eq, dif_pos hk, if_pos rfl, if_neg hdiff, add_zero]
    · by_cases hr : IslandState.cell c = IslandState.cell (fastRight a hk)
      · have he := IslandState.cell.inj hr
        subst c
        refine Or.inl ⟨rfl, rfl, Or.inr rfl, ?_⟩
        rw [fastFwd_eq, dif_pos hk, if_neg (Ne.symm hdiff), if_pos rfl, zero_add]
      · exfalso
        apply hne
        rw [fastFwd_eq, dif_pos hk, if_neg hl, if_neg hr, add_zero]
  · have he : IslandState.cell c = fastTarget a := by
      by_contra h
      apply hne
      rw [fastFwd_eq, dif_neg hk, if_neg h]
    have hka : fastLevel a = islandK n (fastIndex a) := by
      have he' : fastLevel a < islandK n (fastIndex a) + 1 := a.2.1.2
      omega
    rcases fastTarget_cases a with ht | ⟨d, ht, hi, hd, _⟩
    · rw [ht] at he
      cases he
    · have hcd := IslandState.cell.inj (he.trans ht)
      subst d
      refine Or.inr ⟨hi, hd, hka, ?_⟩
      rw [fastFwd_eq, dif_neg hk, if_pos he]

private lemma fastSparse {ι : Type} [Fintype ι] (P : ι → Prop)
    (f : ι → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hu : ∀ i j, P i → P j → i = j)
    (hz : ∀ i, ¬P i → f i = 0)
    (hle : ∀ i, P i → f i ≤ b) :
    ∑ i, f i ≤ b := by
  classical
  by_cases h : ∃ i, P i
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact hle i hi
    · intro j _ hji
      exact hz j (fun hj => hji (hu j i hj hi))
    · simp
  · have he : ∀ i, f i = 0 := fun i => hz i (fun hi => h ⟨i, hi⟩)
    simpa [he] using hb

private lemma fastChoose_le {k l r : ℕ} (h : r = l + 1 ∨ r = l) :
    Nat.choose k l ≤ Nat.choose (k + 1) r := by
  rcases h with hr | hr
  · rw [hr, Nat.choose_succ_succ]
    omega
  · rw [hr]
    cases l with
    | zero => simp
    | succ l =>
      rw [Nat.choose_succ_succ]
      exact Nat.le_add_left _ _

private lemma fastParent_weight {n : ℕ} (a c : IslandCell n)
    (hi : fastIndex a = fastIndex c)
    (hk : fastLevel c = fastLevel a + 1)
    (hl : fastDigit c = fastDigit a + 1 ∨ fastDigit c = fastDigit a) :
    2 * fastBase a ≤ fastBase c / 8 := by
  have hc : (Nat.choose (fastLevel a) (fastDigit a) : ℝ) ≤
      (Nat.choose (fastLevel a + 1) (fastDigit c) : ℝ) := by
    exact_mod_cast fastChoose_le (k := fastLevel a) hl
  unfold fastBase
  rw [← hi, hk, pow_succ]
  have hm := mul_le_mul_of_nonneg_left hc
    (Nat.cast_nonneg (islandA n (fastIndex a)) : (0 : ℝ) ≤ _)
  have hp := mul_le_mul_of_nonneg_right hm
    (show (0 : ℝ) ≤ 16 ^ fastLevel a by positivity)
  linarith

private lemma fastIncoming_inner {n : ℕ} (c : IslandCell n)
    (hk : fastLevel c ≠ 0) :
    (∑ a : IslandCell n, islandFwdCond n false a (.cell c)) ≤
      fastBase c / 4 := by
  let F : IslandCell n → ℝ := fun a => islandFwdCond n false a (.cell c)
  have he (a : IslandCell n) (ha : F a ≠ 0) :
      fastIndex a = fastIndex c ∧ fastLevel c = fastLevel a + 1 ∧
      (fastDigit c = fastDigit a + 1 ∨ fastDigit c = fastDigit a) ∧
      F a ≤ fastBase c / 8 := by
    rcases fastEdge a c ha with ⟨hi, hka, hl, hw⟩ | ⟨_, h0, _, _⟩
    · refine ⟨hi, hka, hl, ?_⟩
      unfold F
      rw [hw]
      exact fastParent_weight a c hi hka hl
    · exact (hk h0).elim
  have hb : 0 ≤ fastBase c / 8 := by unfold fastBase; positivity
  have h₁ : (∑ a, if fastDigit c = fastDigit a then F a else 0) ≤
      fastBase c / 8 := by
    apply fastSparse (fun a => F a ≠ 0 ∧ fastDigit c = fastDigit a) _ _ hb
    · intro a b ha hba
      obtain ⟨hia, hka, _, _⟩ := he a ha.1
      obtain ⟨hib, hkb, _, _⟩ := he b hba.1
      exact fastCell_ext (hia.trans hib.symm) (by omega)
        (ha.2.symm.trans hba.2)
    · intro a ha
      by_cases h : fastDigit c = fastDigit a
      · rw [if_pos h]
        by_contra hn
        exact ha ⟨hn, h⟩
      · rw [if_neg h]
    · intro a ha
      rw [if_pos ha.2]
      exact (he a ha.1).2.2.2
  have h₂ : (∑ a, if fastDigit c = fastDigit a then 0 else F a) ≤
      fastBase c / 8 := by
    apply fastSparse (fun a => F a ≠ 0 ∧ fastDigit c ≠ fastDigit a) _ _ hb
    · intro a b ha hba
      obtain ⟨hia, hka, hla, _⟩ := he a ha.1
      obtain ⟨hib, hkb, hlb, _⟩ := he b hba.1
      have hla' := hla.resolve_right ha.2
      have hlb' := hlb.resolve_right hba.2
      exact fastCell_ext (hia.trans hib.symm) (by omega) (by omega)
    · intro a ha
      by_cases h : fastDigit c = fastDigit a
      · rw [if_pos h]
      · rw [if_neg h]
        by_contra hn
        exact ha ⟨hn, h⟩
    · intro a ha
      rw [if_neg ha.2]
      exact (he a ha.1).2.2.2
  have hsum :
      (∑ a, F a) =
        (∑ a, if fastDigit c = fastDigit a then F a else 0) +
        (∑ a, if fastDigit c = fastDigit a then 0 else F a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp
  change (∑ a, F a) ≤ _
  rw [hsum]
  linarith

private lemma fastBinomial (k : ℕ) :
    (∑ l : Fin (k + 1), (Nat.choose k l.1 : ℝ)) = 2 ^ k := by
  rw [Fin.sum_univ_eq_sum_range (fun l => (Nat.choose k l : ℝ))]
  have h := add_pow (1 : ℝ) 1 k
  norm_num at h
  exact h.symm

private lemma fastLayer_sum {n : ℕ} (i : Fin n)
    (k : Fin (islandK n (i.1 + 1) + 1)) :
    (∑ l : Fin (k.1 + 1), 4 * fastBase (n := n) ⟨i, k, l⟩) =
      4 * (islandA n (i.1 + 1) : ℝ) * 32 ^ k.1 := by
  simp only [fastBase, fastIndex, fastLevel, fastDigit]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, fastBinomial]
  rw [show (32 : ℝ) = 2 * 16 by norm_num, mul_pow]
  ring

private lemma fastLayer_bound {n : ℕ} (j k : ℕ)
    (F : IslandCell n → ℝ)
    (h : ∀ a, F a ≠ 0 →
      fastIndex a = j ∧ fastLevel a = k ∧ F a ≤ 4 * fastBase a) :
    (∑ a, F a) ≤ 4 * (islandA n j : ℝ) * 32 ^ k := by
  rw [Fintype.sum_sigma]
  apply fastSparse (fun i : Fin n => i.1 + 1 = j) _ _ (by positivity)
  · intro i i' hi hi'
    exact Fin.ext (by omega)
  · intro i hi
    apply Finset.sum_eq_zero
    intro a _
    by_contra ha
    exact hi (h ⟨i, a⟩ ha).1
  · intro i hi
    rw [Fintype.sum_sigma]
    apply fastSparse (fun u : Fin (islandK n (i.1 + 1) + 1) => u.1 = k)
      _ _ (by positivity)
    · intro u v hu hv
      exact Fin.ext (hu.trans hv.symm)
    · intro u hu
      apply Finset.sum_eq_zero
      intro l _
      by_contra hl
      exact hu (h ⟨i, u, l⟩ hl).2.1
    · intro u hu
      calc
        _ ≤ ∑ l : Fin (u.1 + 1), 4 * fastBase (n := n) ⟨i, u, l⟩ := by
          apply Finset.sum_le_sum
          intro l _
          by_cases hl : F ⟨i, u, l⟩ = 0
          · rw [hl]
            unfold fastBase
            positivity
          · exact (h ⟨i, u, l⟩ hl).2.2
        _ = 4 * (islandA n (i.1 + 1) : ℝ) * 32 ^ u.1 :=
          fastLayer_sum i u
        _ = _ := by rw [hu, hi]

private lemma fastA_step (n i : ℕ) (hi : i + 1 ≤ n) :
    islandA n i = n ^ 2 * 32 ^ islandK n (i + 1) * islandA n (i + 1) := by
  unfold islandA
  rw [show n - i = (n - (i + 1)) + 1 by omega, islandARev,
    show n - (n - (i + 1)) = i + 1 by omega]

private lemma fastIncoming_origin {n : ℕ} (hn : 2 ≤ n) (c : IslandCell n)
    (hk : fastLevel c = 0) :
    (∑ a : IslandCell n, islandFwdCond n false a (.cell c)) ≤ fastBase c := by
  let F : IslandCell n → ℝ := fun a => islandFwdCond n false a (.cell c)
  have he (a : IslandCell n) (ha : F a ≠ 0) :
      fastIndex a = fastIndex c + 1 ∧
      fastLevel a = islandK n (fastIndex c + 1) ∧
      F a ≤ 4 * fastBase a := by
    rcases fastEdge a c ha with ⟨_, hka, _, _⟩ | ⟨hi, _, hka, hw⟩
    · omega
    · exact ⟨hi, hka.trans (congrArg (islandK n) hi), le_of_eq hw⟩
  by_cases hj : fastIndex c + 1 ≤ n
  · have hsum := fastLayer_bound (fastIndex c + 1)
      (islandK n (fastIndex c + 1)) F he
    have hd : fastDigit c = 0 := by
      have h : fastDigit c < fastLevel c + 1 := c.2.2.2
      omega
    have hb : fastBase c = (islandA n (fastIndex c) : ℝ) := by
      simp [fastBase, hk, hd]
    have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    change (∑ a, F a) ≤ _
    apply hsum.trans
    rw [hb, fastA_step n (fastIndex c) hj]
    push_cast
    have hh := mul_le_mul_of_nonneg_right hn2
      (show 0 ≤ (32 : ℝ) ^ islandK n (fastIndex c + 1) *
        (islandA n (fastIndex c + 1) : ℝ) by positivity)
    linarith
  · have hz : ∀ a, F a = 0 := by
      intro a
      by_contra ha
      have hi := (he a ha).1
      have hi' : fastIndex a ≤ n := a.1.2
      omega
    change (∑ a, F a) ≤ _
    simp only [hz, Finset.sum_const_zero]
    exact (fastBase_pos hn c).le

private def fastBackFactor {n : ℕ} (c : IslandCell n) : ℝ :=
  if fastLevel c = 0 then 1 else 1 / 4

private lemma fastIncoming {n : ℕ} (hn : 2 ≤ n) (c : IslandCell n) :
    (∑ a : IslandCell n, islandFwdCond n false a (.cell c)) ≤
      fastBase c * fastBackFactor c := by
  unfold fastBackFactor
  split
  · rename_i h
    rw [mul_one]
    exact fastIncoming_origin hn c h
  · rename_i h
    simpa only [mul_one_div] using fastIncoming_inner c h

private def fastJump {n : ℕ} (c : IslandCell n) (f : IslandState n → ℝ) : ℝ :=
  if h : fastLevel c < islandK n (fastIndex c) then
    2 * (f (.cell (fastLeft c h)) - f (.cell c)) +
    2 * (f (.cell (fastRight c h)) - f (.cell c))
  else 4 * (f (fastTarget c) - f (.cell c))

private lemma fastForward_sum {n : ℕ} (c : IslandCell n)
    (f : IslandState n → ℝ) :
    (∑ z, islandFwdCond n false c z * (f z - f (.cell c))) =
      fastBase c * fastJump c f := by
  by_cases hk : fastLevel c < islandK n (fastIndex c)
  · simp only [fastFwd_eq, dif_pos hk, fastJump, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · simp only [fastFwd_eq, dif_neg hk, fastJump, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring

private lemma fastFlux_split {n : ℕ} (c : IslandCell n)
    (f : IslandState n → ℝ) :
    (∑ y, islandGenerator n false (.cell c) y * f y) =
      (fastBase c * fastJump c f +
        ∑ a : IslandCell n, islandFwdCond n false a (.cell c) *
          (f (.cell a) - f (.cell c))) / (fastTheta c * fastBase c) := by
  rw [fastFlux, fastMass_eq]
  have he (y : IslandState n) :
      islandCond n false (.cell c) y * (f y - f (.cell c)) =
        islandFwdCond n false c y * (f y - f (.cell c)) +
        fastDirected y (.cell c) * (f y - f (.cell c)) := by
    by_cases h : IslandState.cell c = y
    · subst y
      simp
    · rw [fastCond_eq, if_neg h, add_mul]
      rfl
  simp_rw [he]
  rw [Finset.sum_add_distrib, fastForward_sum, fastState_sum
    (fun y => fastDirected y (.cell c) * (f y - f (.cell c)))]
  simp [fastDirected]

private lemma fastDrift {n : ℕ} (hn : 2 ≤ n) (c : IslandCell n)
    (f : IslandState n → ℝ) (D R : ℝ) (hD : 0 ≤ D)
    (hb : ∀ a : IslandCell n, islandFwdCond n false a (.cell c) ≠ 0 →
      f (.cell a) - f (.cell c) ≤ D)
    (hj : fastJump c f + fastBackFactor c * D ≤ R) :
    (∑ y, islandGenerator n false (.cell c) y * f y) ≤ R / fastTheta c := by
  have hbase := fastBase_pos hn c
  have htheta := fastTheta_pos c
  have hin :
      (∑ a : IslandCell n, islandFwdCond n false a (.cell c) *
        (f (.cell a) - f (.cell c))) ≤ fastBase c * fastBackFactor c * D := by
    calc
      _ ≤ ∑ a : IslandCell n, islandFwdCond n false a (.cell c) * D := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : islandFwdCond n false a (.cell c) = 0
        · simp [ha]
        · exact mul_le_mul_of_nonneg_left (hb a ha) (fastFwd_nonneg a _)
      _ = (∑ a : IslandCell n, islandFwdCond n false a (.cell c)) * D := by
        rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (fastIncoming hn c) hD
  rw [fastFlux_split]
  calc
    _ ≤ (fastBase c * R) / (fastTheta c * fastBase c) := by
      apply div_le_div_of_nonneg_right _ (mul_pos htheta hbase).le
      linarith [mul_le_mul_of_nonneg_left hj hbase.le]
    _ = R / fastTheta c := by
      field_simp

private lemma fastK_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    islandK n i ≤ islandK n j := by
  unfold islandK
  exact Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) h)

private lemma fastK_succ (n i : ℕ) :
    islandK n (i + 1) = 2 * islandK n i := by
  unfold islandK
  rw [pow_succ]
  ring

private lemma fastTime_identity {n : ℕ} (c : IslandCell n) :
    (islandK n (fastIndex c) : ℝ) * fastTheta c = (islandTStar n : ℝ) := by
  have hi : fastIndex c ≤ n := c.1.2
  have he : islandK n (fastIndex c) * islandTheta n (fastIndex c) =
      islandTStar n := by
    unfold islandK islandTheta islandTStar
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
  unfold fastTheta
  exact_mod_cast he

private def fastDistance {n : ℕ} (c : IslandCell n) : ℕ :=
  2 * islandK n (fastIndex c) + fastIndex c - fastLevel c

private def fastTest (n : ℕ) : IslandState n → ℝ
  | .omega => 0
  | .cell c => 2 ^ fastDistance c

private lemma fastTest_pos {n : ℕ} (c : IslandCell n) :
    0 < fastTest n (.cell c) := by
  simp only [fastTest]
  positivity

private lemma fastTest_nonneg (n : ℕ) (z : IslandState n) :
    0 ≤ fastTest n z := by
  cases z with
  | omega => exact le_rfl
  | cell c => exact (fastTest_pos c).le

private lemma fastDistance_parent {n : ℕ} (a c : IslandCell n)
    (ha : islandFwdCond n false a (.cell c) ≠ 0) :
    fastDistance a = fastDistance c + 1 := by
  rcases fastEdge a c ha with ⟨hi, hk, _, _⟩ | ⟨hi, hk, he, _⟩
  · have hkc : fastLevel c ≤ islandK n (fastIndex c) :=
      Nat.le_of_lt_succ c.2.1.2
    unfold fastDistance
    rw [hi]
    omega
  · unfold fastDistance
    rw [he, hi, fastK_succ, hk]
    omega

private lemma fastTest_jump {n : ℕ} (c : IslandCell n) :
    fastJump c (fastTest n) ≤ -2 * fastTest n (.cell c) := by
  unfold fastJump
  split
  · rename_i hk
    have hl : fastDistance c = fastDistance (fastLeft c hk) + 1 := by
      change 2 * islandK n (fastIndex c) + fastIndex c - fastLevel c =
        2 * islandK n (fastIndex c) + fastIndex c - (fastLevel c + 1) + 1
      omega
    have hr : fastDistance (fastRight c hk) = fastDistance (fastLeft c hk) := rfl
    simp only [fastTest, hr, hl, pow_succ]
    linarith
  · rename_i hk
    have he : fastLevel c = islandK n (fastIndex c) := by
      have hh : fastLevel c < islandK n (fastIndex c) + 1 := c.2.1.2
      omega
    rcases fastTarget_cases c with ht | ⟨d, ht, hi, hd, _⟩
    · rw [ht]
      change 4 * (0 - fastTest n (.cell c)) ≤ _
      linarith [fastTest_pos c]
    · have hdist : fastDistance c = fastDistance d + 1 := by
        unfold fastDistance
        rw [he, hi, fastK_succ, hd]
        omega
      rw [ht]
      simp only [fastTest, hdist, pow_succ]
      linarith

private lemma fastTest_drift {n : ℕ} (hn : 2 ≤ n) (c : IslandCell n) :
    (∑ y, islandGenerator n false (.cell c) y * fastTest n y) ≤
      -fastTest n (.cell c) / fastTheta c := by
  apply fastDrift hn c (fastTest n) (fastTest n (.cell c))
    (-fastTest n (.cell c)) (fastTest_pos c).le
  · intro a ha
    have hd := fastDistance_parent a c ha
    simp only [fastTest, hd, pow_succ]
    linarith
  · have hj := fastTest_jump c
    have hp := fastTest_pos c
    unfold fastBackFactor
    split <;> linarith

private def fastScore {n : ℕ} (c : IslandCell n) : ℝ :=
  (30 * (fastDigit c : ℝ) - 17 * (fastLevel c : ℝ)) / 1000

private def fastCeiling (n m : ℕ) : ℝ :=
  Real.exp ((islandK n m : ℝ) / 4000)

private def fastRaw {n : ℕ} (m : ℕ) (c : IslandCell n) : ℝ :=
  if fastIndex c + 1 < m then fastCeiling n m
  else if fastIndex c + 1 = m then 2 * Real.exp (fastScore c)
  else 2

private def fastWall (n m : ℕ) : IslandState n → ℝ
  | .omega => 0
  | .cell c => min (fastCeiling n m) (fastRaw m c)

private lemma fastCeiling_pos (n m : ℕ) : 0 < fastCeiling n m :=
  Real.exp_pos _

private lemma fastRaw_pos {n : ℕ} (m : ℕ) (c : IslandCell n) :
    0 < fastRaw m c := by
  unfold fastRaw
  split_ifs
  · exact fastCeiling_pos _ _
  · positivity
  · norm_num

private lemma fastWall_nonneg (n m : ℕ) (z : IslandState n) :
    0 ≤ fastWall n m z := by
  cases z with
  | omega => exact le_rfl
  | cell c =>
    exact le_min (fastCeiling_pos n m).le (fastRaw_pos m c).le

private lemma fastWall_le (n m : ℕ) (z : IslandState n) :
    fastWall n m z ≤ fastCeiling n m := by
  cases z with
  | omega => exact (fastCeiling_pos _ _).le
  | cell c => exact min_le_left _ _

private lemma fastWall_raw {n : ℕ} (m : ℕ) (c : IslandCell n) :
    fastWall n m (.cell c) ≤ fastRaw m c :=
  min_le_right _ _

private lemma fastWall_upper {n : ℕ} (m : ℕ) (c : IslandCell n)
    (hi : m < fastIndex c + 1) :
    fastWall n m (.cell c) ≤ 2 := by
  apply (fastWall_raw m c).trans
  simp [fastRaw, show ¬fastIndex c + 1 < m by omega,
    show fastIndex c + 1 ≠ m by omega]

private lemma fastWall_middle {n : ℕ} (m : ℕ) (c : IslandCell n)
    (hi : fastIndex c + 1 = m) :
    fastWall n m (.cell c) ≤ 2 * Real.exp (fastScore c) := by
  apply (fastWall_raw m c).trans
  simp [fastRaw, hi]

private lemma fastWall_origin {n : ℕ} (m : ℕ) (c : IslandCell n)
    (hi : m ≤ fastIndex c + 1) (hk : fastLevel c = 0) :
    fastWall n m (.cell c) ≤ 2 := by
  rcases hi.eq_or_lt with he | he
  · have hd : fastDigit c = 0 := by
      have hh : fastDigit c < fastLevel c + 1 := c.2.2.2
      omega
    have h := fastWall_middle m c he.symm
    simpa [fastScore, hd, hk] using h
  · exact fastWall_upper m c he

private lemma fastExp_upper (x y : ℝ) (hx : 0 < 1 - x)
    (hy : 1 ≤ (1 - x) * y) : Real.exp x ≤ y := by
  have he : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have hm := mul_le_mul_of_nonneg_right he (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
  exact le_of_mul_le_mul_left (hm.trans hy) hx

private lemma fastExp_ratio {x y d b : ℝ} (h : x ≤ d + y)
    (he : Real.exp d ≤ b) :
    2 * Real.exp x ≤ b * (2 * Real.exp y) := by
  have h₁ := Real.exp_le_exp.mpr h
  rw [Real.exp_add] at h₁
  have h₂ := mul_le_mul_of_nonneg_right he (Real.exp_pos y).le
  linarith

private lemma fastExp_left :
    Real.exp ((13 : ℝ) / 1000) ≤ 10132 / 10000 :=
  fastExp_upper _ _ (by norm_num) (by norm_num)

private lemma fastExp_right :
    Real.exp (-(17 : ℝ) / 1000) ≤ 9833 / 10000 :=
  fastExp_upper _ _ (by norm_num) (by norm_num)

private lemma fastExp_back :
    Real.exp ((17 : ℝ) / 1000) ≤ 1018 / 1000 :=
  fastExp_upper _ _ (by norm_num) (by norm_num)

private lemma fastScore_back {n : ℕ} (a c : IslandCell n)
    (hk : fastLevel c = fastLevel a + 1)
    (hl : fastDigit c = fastDigit a + 1 ∨ fastDigit c = fastDigit a) :
    fastScore a ≤ 17 / 1000 + fastScore c := by
  unfold fastScore
  rcases hl with hl | hl <;> rw [hk, hl] <;> push_cast <;> linarith

private lemma fastScore_bad {n : ℕ} (m : ℕ) (c : IslandCell n)
    (hi : fastIndex c + 1 = m)
    (hk : fastLevel c = islandK n (fastIndex c))
    (hl : 7 * islandK n (fastIndex c) < 12 * fastDigit c) :
    2 * fastCeiling n m ≤ 2 * Real.exp (fastScore c) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold fastCeiling
  apply Real.exp_le_exp.mpr
  rw [← hi, fastK_succ]
  unfold fastScore
  rw [hk]
  have hl' : 7 * (islandK n (fastIndex c) : ℝ) <
      12 * (fastDigit c : ℝ) := by exact_mod_cast hl
  push_cast
  linarith

private lemma fastWall_at_cap {n : ℕ} (m : ℕ) (c : IslandCell n)
    (hc : fastCeiling n m ≤ fastRaw m c) :
    (∑ y, islandGenerator n false (.cell c) y * fastWall n m y) ≤ 0 := by
  rw [fastFlux]
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonpos
  intro y _
  have hy : fastWall n m y ≤ fastWall n m (.cell c) := by
    rw [fastWall, min_eq_left hc]
    exact fastWall_le n m y
  have hcond : 0 ≤ islandCond n false (.cell c) y := by
    rw [fastCond_eq]
    split
    · exact le_rfl
    · exact add_nonneg (fastDirected_nonneg _ _) (fastDirected_nonneg _ _)
  exact mul_nonpos_of_nonneg_of_nonpos hcond (sub_nonpos.mpr hy)

private lemma fastWall_high {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (c : IslandCell n)
    (hi : m < fastIndex c + 1) (hc : fastWall n m (.cell c) = 2) :
    (∑ y, islandGenerator n false (.cell c) y * fastWall n m y) ≤ 0 := by
  have h := fastDrift hn c (fastWall n m) 0 0 le_rfl
  rw [zero_div] at h
  apply h
  · intro a ha
    have hai : m < fastIndex a + 1 := by
      rcases fastEdge a c ha with ⟨he, _, _, _⟩ | ⟨he, _, _, _⟩ <;> omega
    rw [hc]
    exact sub_nonpos.mpr (fastWall_upper m a hai)
  · rw [mul_zero, add_zero]
    unfold fastJump
    split
    · rename_i hk
      have hl := fastWall_upper m (fastLeft c hk) hi
      have hr := fastWall_upper m (fastRight c hk) hi
      rw [hc]
      linarith
    · have ht : fastWall n m (fastTarget c) ≤ 2 := by
        rcases fastTarget_cases c with he | ⟨d, he, hd, hk, _⟩
        · rw [he]
          simp [fastWall]
        · rw [he]
          exact fastWall_origin m d (by omega) hk
      rw [hc]
      linarith

private lemma fastWall_middle_back {n : ℕ} (m : ℕ) (c : IslandCell n)
    (hi : fastIndex c + 1 = m)
    (hc : fastWall n m (.cell c) = 2 * Real.exp (fastScore c))
    (a : IslandCell n) (ha : islandFwdCond n false a (.cell c) ≠ 0) :
    fastWall n m (.cell a) - fastWall n m (.cell c) ≤
      (if fastLevel c = 0 then 0 else
        (18 / 1000) * fastWall n m (.cell c)) := by
  rcases fastEdge a c ha with ⟨hia, hk, hl, _⟩ | ⟨hia, hk, _, _⟩
  · rw [if_neg (show fastLevel c ≠ 0 by omega)]
    have h₁ := fastWall_middle m a (by omega)
    have h₂ := fastExp_ratio (fastScore_back a c hk hl) fastExp_back
    rw [hc]
    linarith
  · rw [if_pos hk]
    have h₁ := fastWall_upper m a (by omega)
    have hd : fastDigit c = 0 := by
      have hh : fastDigit c < fastLevel c + 1 := c.2.2.2
      omega
    have hc' : fastWall n m (.cell c) = 2 := by
      simpa [fastScore, hk, hd] using hc
    linarith

private lemma fastWall_middle_jump {n : ℕ} (m : ℕ) (c : IslandCell n)
    (hi : fastIndex c + 1 = m)
    (hc : fastWall n m (.cell c) = 2 * Real.exp (fastScore c)) :
    fastJump c (fastWall n m) ≤
      -(7 / 1000) * fastWall n m (.cell c) := by
  have hp := fastWall_nonneg n m (.cell c)
  unfold fastJump
  split
  · rename_i hk
    have hl := fastWall_middle m (fastLeft c hk) hi
    have hr := fastWall_middle m (fastRight c hk) hi
    have hsl : fastScore (fastLeft c hk) ≤ 13 / 1000 + fastScore c := by
      change (30 * ((fastDigit c + 1 : ℕ) : ℝ) -
        17 * ((fastLevel c + 1 : ℕ) : ℝ)) / 1000 ≤ 13 / 1000 + fastScore c
      unfold fastScore
      push_cast
      linarith
    have hsr : fastScore (fastRight c hk) ≤ -(17 : ℝ) / 1000 + fastScore c := by
      change (30 * (fastDigit c : ℝ) -
        17 * ((fastLevel c + 1 : ℕ) : ℝ)) / 1000 ≤ -(17 : ℝ) / 1000 + fastScore c
      unfold fastScore
      push_cast
      linarith
    have hl' := hl.trans (fastExp_ratio hsl fastExp_left)
    have hr' := hr.trans (fastExp_ratio hsr fastExp_right)
    rw [hc]
    linarith
  · rename_i hk
    have hke : fastLevel c = islandK n (fastIndex c) := by
      have h : fastLevel c < islandK n (fastIndex c) + 1 := c.2.1.2
      omega
    rcases fastTarget_cases c with ht | ⟨d, ht, _, _, hl⟩
    · rw [ht]
      change 4 * (0 - fastWall n m (.cell c)) ≤ _
      linarith
    · have hbad := fastScore_bad m c hi hke hl
      have hle := fastWall_le n m (fastTarget c)
      linarith

private lemma fastWall_super {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (c : IslandCell n) :
    (∑ y, islandGenerator n false (.cell c) y * fastWall n m y) ≤ 0 := by
  by_cases hcap : fastCeiling n m ≤ fastRaw m c
  · exact fastWall_at_cap m c hcap
  have he : fastWall n m (.cell c) = fastRaw m c :=
    min_eq_right (le_of_not_ge hcap)
  rcases lt_trichotomy (fastIndex c + 1) m with hi | hi | hi
  · exfalso
    apply hcap
    simp [fastRaw, hi]
  · have hc : fastWall n m (.cell c) = 2 * Real.exp (fastScore c) := by
      rw [he]
      simp [fastRaw, hi]
    let D := if fastLevel c = 0 then (0 : ℝ)
      else (18 / 1000) * fastWall n m (.cell c)
    have hp := fastWall_nonneg n m (.cell c)
    have hD : 0 ≤ D := by
      unfold D
      split
      · exact le_rfl
      · positivity
    have h := fastDrift hn c (fastWall n m) D 0 hD
      (fastWall_middle_back m c hi hc)
    rw [zero_div] at h
    apply h
    have hj := fastWall_middle_jump m c hi hc
    unfold D fastBackFactor
    split <;> linarith
  · apply fastWall_high hn m c hi
    rw [he]
    simp [fastRaw, show ¬fastIndex c + 1 < m by omega,
      show fastIndex c + 1 ≠ m by omega]

private def fastBarrier (n m : ℕ) (z : IslandState n) : ℝ :=
  2 + fastWall n m z

private lemma fastBarrier_nonneg (n m : ℕ) (z : IslandState n) :
    0 ≤ fastBarrier n m z := by
  unfold fastBarrier
  linarith [fastWall_nonneg n m z]

private lemma fastBarrier_super {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (c : IslandCell n) :
    (∑ y, islandGenerator n false (.cell c) y * fastBarrier n m y) ≤ 0 := by
  simp only [fastBarrier, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, fastRow, zero_mul, zero_add]
  exact fastWall_super hn m c

private lemma fastBarrier_start {n : ℕ} (c : IslandCell n) :
    fastBarrier n (fastIndex c) (.cell c) ≤ 4 := by
  unfold fastBarrier
  linarith [fastWall_upper (fastIndex c) c (by omega)]

private def fastRegion (n m : ℕ) (C : ℝ) : IslandState n → Prop
  | .omega => False
  | .cell c => (islandK n m : ℝ) ≤ 4000 * C * (islandK n (fastIndex c) : ℝ)

private lemma fastRegion_start {n : ℕ} (C : ℝ) (hC : 1 ≤ C)
    (c : IslandCell n) :
    fastRegion n (fastIndex c) C (.cell c) := by
  change (islandK n (fastIndex c) : ℝ) ≤
    4000 * C * (islandK n (fastIndex c) : ℝ)
  have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4000 * C by linarith)
    (Nat.cast_nonneg (islandK n (fastIndex c)) : (0 : ℝ) ≤ _)
  simpa using h

private lemma fastRegion_outside {n : ℕ} (hn : 2 ≤ n)
    (m : ℕ) (C : ℝ) (hC : 1 ≤ C)
    (hm : ∀ i : Fin n, (islandTotalMass n : ℝ) /
      (islandMass n (islandOrigin n i) : ℝ) ≤
      Real.exp (C * (islandK n (i.1 + 1) : ℝ)))
    (z : IslandState n) (hz : ¬fastRegion n m C z) :
    (islandTotalMass n : ℝ) ≤ fastBarrier n m z * fastMu n z := by
  cases z with
  | omega =>
    simpa [fastBarrier, fastWall] using fastOmega_mass n hn
  | cell c =>
    change ¬(islandK n m : ℝ) ≤
      4000 * C * (islandK n (fastIndex c) : ℝ) at hz
    have hi : fastIndex c + 1 < m := by
      by_contra h
      have h₁ := fastK_mono n (show m ≤ fastIndex c + 1 by omega)
      rw [fastK_succ] at h₁
      have h₂ : (islandK n m : ℝ) ≤ 2 * (islandK n (fastIndex c) : ℝ) := by
        exact_mod_cast h₁
      apply hz
      exact h₂.trans (mul_le_mul_of_nonneg_right
        (show (2 : ℝ) ≤ 4000 * C by linarith) (Nat.cast_nonneg _))
    have he : fastWall n m (.cell c) = fastCeiling n m := by
      simp [fastWall, fastRaw, hi]
    have hex : Real.exp (C * (islandK n (fastIndex c) : ℝ)) ≤
        fastCeiling n m := by
      unfold fastCeiling
      apply Real.exp_le_exp.mpr
      linarith [lt_of_not_ge hz]
    apply (fastCell_mass_bound hn C hm c).trans
    apply mul_le_mul_of_nonneg_right _ (fastMu_pos n hn _).le
    unfold fastBarrier
    rw [he]
    linarith

private def fastRate (n m : ℕ) (C : ℝ) : ℝ :=
  (islandK n m : ℝ) / (4000 * C * (islandTStar n : ℝ))

private lemma fastTStar_pos (n : ℕ) (hn : 2 ≤ n) :
    0 < (islandTStar n : ℝ) := by
  have hn' : 0 < n := by omega
  unfold islandTStar
  positivity

private lemma fastRate_nonneg (n m : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    0 ≤ fastRate n m C := by
  have hC' : 0 < C := by linarith
  unfold fastRate
  positivity

private lemma fastRegion_decay {n : ℕ} (hn : 2 ≤ n)
    (m : ℕ) (C : ℝ) (hC : 1 ≤ C)
    (z : IslandState n) (hz : fastRegion n m C z) :
    (∑ y, islandGenerator n false z y * fastTest n y) ≤
      -fastRate n m C * fastTest n z := by
  cases z with
  | omega => exact False.elim hz
  | cell c =>
    change (islandK n m : ℝ) ≤
      4000 * C * (islandK n (fastIndex c) : ℝ) at hz
    have hC' : 0 < C := by linarith
    have ht := fastTStar_pos n hn
    have hθ := fastTheta_pos c
    have hrate : fastRate n m C * fastTheta c ≤ 1 := by
      unfold fastRate
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
      rw [← fastTime_identity c, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hz hθ.le
    apply (fastTest_drift hn c).trans
    rw [div_le_iff₀ hθ]
    have he := mul_le_mul_of_nonneg_right hrate (fastTest_pos c).le
    linarith

private def fastConstant (C : ℝ) : ℝ := 4000 * C * C + 5

private lemma fastConstant_ge (C : ℝ) : 5 ≤ fastConstant C := by
  unfold fastConstant
  nlinarith [sq_nonneg C]

private lemma fastTime_decay {n : ℕ} (hn : 2 ≤ n)
    (C : ℝ) (hC : 1 ≤ C)
    (hm : ∀ i : Fin n, (islandTotalMass n : ℝ) /
      (islandMass n (islandOrigin n i) : ℝ) ≤
      Real.exp (C * (islandK n (i.1 + 1) : ℝ)))
    (c : IslandCell n) (t : ℝ)
    (ht : fastConstant C * (islandTStar n : ℝ) ≤ t) :
    Real.exp (-fastRate n (fastIndex c) C * t) * (islandTotalMass n : ℝ) ≤
      fastMu n (.cell c) := by
  have hC' : 0 < C := by linarith
  have hT := fastTStar_pos n hn
  have ht' : 4000 * C * C * (islandTStar n : ℝ) ≤ t := by
    unfold fastConstant at ht
    linarith
  have hrate : C * (islandK n (fastIndex c) : ℝ) ≤
      fastRate n (fastIndex c) C * t := by
    unfold fastRate
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_left ht'
      (Nat.cast_nonneg (islandK n (fastIndex c)) : (0 : ℝ) ≤ _)
    linarith
  have hex : Real.exp (-fastRate n (fastIndex c) C * t +
      C * (islandK n (fastIndex c) : ℝ)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ Real.exp (-fastRate n (fastIndex c) C * t) *
        (Real.exp (C * (islandK n (fastIndex c) : ℝ)) * fastMu n (.cell c)) :=
      mul_le_mul_of_nonneg_left (fastCell_mass_bound hn C hm c) (Real.exp_pos _).le
    _ = Real.exp (-fastRate n (fastIndex c) C * t +
          C * (islandK n (fastIndex c) : ℝ)) * fastMu n (.cell c) := by
      rw [Real.exp_add, mul_assoc]
    _ ≤ 1 * fastMu n (.cell c) :=
      mul_le_mul_of_nonneg_right hex (fastMu_pos n hn _).le
    _ = _ := one_mul _

private lemma fastCell_estimate {n : ℕ} (hn : 2 ≤ n)
    (C : ℝ) (hC : 1 ≤ C)
    (hm : ∀ i : Fin n, (islandTotalMass n : ℝ) /
      (islandMass n (islandOrigin n i) : ℝ) ≤
      Real.exp (C * (islandK n (i.1 + 1) : ℝ)))
    (c : IslandCell n) (t : ℝ)
    (ht : fastConstant C * (islandTStar n : ℝ) ≤ t) :
    islandKernel n false t (.cell c) (.cell c) ≤
      fastConstant C / (islandTotalMass n : ℝ) := by
  classical
  have hT := fastTStar_pos n hn
  have hconst := fastConstant_ge C
  have ht0 : 0 ≤ t :=
    (mul_nonneg (show 0 ≤ fastConstant C by linarith) hT.le).trans ht
  have hN := fastTotal_pos n hn
  have hμ := fastMu_pos n hn (.cell c)
  have hp : ∀ z, fastRegion n (fastIndex c) C z → 0 < fastTest n z := by
    intro z hz
    cases z with
    | omega => exact False.elim hz
    | cell d => exact fastTest_pos d
  have hs : ∀ z, fastRegion n (fastIndex c) C z →
      (∑ y, islandGenerator n false z y * fastBarrier n (fastIndex c) y) ≤ 0 := by
    intro z hz
    cases z with
    | omega => exact False.elim hz
    | cell d => exact fastBarrier_super hn _ d
  have he := fastComparison (islandGenerator n false) (fastMu n)
    (fastMu_pos n hn) (fastOff n) (fastRow n) (fastRev n hn)
    (fastRegion n (fastIndex c) C) (fastRate n (fastIndex c) C)
    (islandTotalMass n : ℝ) (fastRate_nonneg _ _ _ hC) hN.le
    (fastTest n) (fastBarrier n (fastIndex c))
    (fastTest_nonneg n) hp (fastBarrier_nonneg n _)
    (fastRegion_decay hn _ C hC) hs
    (fastRegion_outside hn _ C hC hm)
    (.cell c) (fastRegion_start C hC c) t ht0
  have hd := fastTime_decay hn C hC hm c t ht
  have hb := mul_le_mul_of_nonneg_right (fastBarrier_start c) hμ.le
  have hfinal := mul_le_mul_of_nonneg_right hconst hμ.le
  change matExp (t • islandGenerator n false) (.cell c) (.cell c) /
    fastMu n (.cell c) ≤ _
  rw [div_le_div_iff₀ hμ hN]
  linarith

private lemma fastOmega_estimate {n : ℕ} (hn : 2 ≤ n)
    (C : ℝ) (t : ℝ)
    (ht : fastConstant C * (islandTStar n : ℝ) ≤ t) :
    islandKernel n false t .omega .omega ≤
      fastConstant C / (islandTotalMass n : ℝ) := by
  have hT := fastTStar_pos n hn
  have hconst := fastConstant_ge C
  have ht0 : 0 ≤ t :=
    (mul_nonneg (show 0 ≤ fastConstant C by linarith) hT.le).trans ht
  have hμ := fastMu_pos n hn .omega
  have hN := fastTotal_pos n hn
  have hle : matExp (t • islandGenerator n false) .omega .omega ≤ 1 := by
    calc
      _ ≤ ∑ y, matExp (t • islandGenerator n false) .omega y :=
        Finset.single_le_sum
          (fun y _ => matExp_nonneg_of_offdiag _ (fastOff n) t ht0 .omega y)
          (Finset.mem_univ _)
      _ = 1 := matExp_row_sum_eq_one _ (fastRow n) t .omega
  change matExp (t • islandGenerator n false) .omega .omega /
    fastMu n .omega ≤ _
  rw [div_le_div_iff₀ hμ hN]
  calc
    _ ≤ 1 * (islandTotalMass n : ℝ) :=
      mul_le_mul_of_nonneg_right hle hN.le
    _ ≤ 2 * fastMu n .omega := by
      rw [one_mul]
      exact fastOmega_mass n hn
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hμ.le

end

/-- **Lemma 4.3 (`lem:fast`):** For the first weight (`useSecond = false`), there is a constant
`C₂ > 0` independent of `n` such that for all `n ≥ 2`, all states `z : IslandState n`, and all
`t ≥ C₂ * t_*`, `islandKernel n false t z z ≤ C₂ / N`. -/
theorem lem_fast :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (z : IslandState n) (t : ℝ),
        C₂ * (islandTStar n : ℝ) ≤ t →
        islandKernel n false t z z ≤ C₂ / (islandTotalMass n : ℝ) := by
  obtain ⟨C₁, _, hm⟩ := lem_mass
  let C := max 1 C₁
  have hC : 1 ≤ C := le_max_left _ _
  have hC₁ : C₁ ≤ C := le_max_right _ _
  refine ⟨fastConstant C, by linarith [fastConstant_ge C], ?_⟩
  intro n hn z t ht
  have hm' : ∀ i : Fin n, (islandTotalMass n : ℝ) /
      (islandMass n (islandOrigin n i) : ℝ) ≤
      Real.exp (C * (islandK n (i.1 + 1) : ℝ)) := by
    intro i
    apply (hm n hn i).trans
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hC₁ (Nat.cast_nonneg _))
  cases z with
  | omega => exact fastOmega_estimate hn C t ht
  | cell c => exact fastCell_estimate hn C hC hm' c t ht

end HeatKernelQI

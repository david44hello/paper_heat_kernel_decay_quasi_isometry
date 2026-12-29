-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatKernelQI.Defs
public import HeatKernelQI.FiniteMarkov
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators Topology

namespace HeatKernelQI

namespace SlowProof

noncomputable section

set_option maxHeartbeats 2000000

private def width {n : ℕ} (i : Fin n) : ℕ :=
  islandK n (i.val + 1)

private def dep {n : ℕ} (c : IslandCell n) : ℕ := c.2.1.val

private def ell {n : ℕ} (c : IslandCell n) : ℕ := c.2.2.val

private def rootCell {n : ℕ} (i : Fin n) : IslandCell n :=
  ⟨i, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩⟩

private def base {n : ℕ} (c : IslandCell n) : ℝ :=
  (islandA n (c.1.val + 1) : ℝ) * (Nat.choose (dep c) (ell c) : ℝ) *
    (16 : ℝ) ^ dep c

private def theta {n : ℕ} (c : IslandCell n) : ℝ :=
  (islandTheta n (c.1.val + 1) : ℝ)

private lemma dep_le {n : ℕ} (c : IslandCell n) :
    dep c ≤ width c.1 :=
  Nat.le_of_lt_succ c.2.1.isLt

private lemma ell_le {n : ℕ} (c : IslandCell n) :
    ell c ≤ dep c :=
  Nat.le_of_lt_succ c.2.2.isLt

private lemma width_ge {n : ℕ} (i : Fin n) :
    n ≤ width i := by
  unfold width islandK
  exact Nat.le_mul_of_pos_right _ (by positivity)

private lemma width_pos {n : ℕ} (i : Fin n) :
    0 < width i :=
  lt_of_lt_of_le (Nat.zero_lt_of_lt i.isLt) (width_ge i)

private lemma theta_pos {n : ℕ} (c : IslandCell n) :
    0 < theta c := by
  unfold theta islandTheta
  positivity

private lemma scale_eq {n : ℕ} (c : IslandCell n) :
    (islandTStar n : ℝ) = (width c.1 : ℝ) * theta c := by
  have hi : c.1.val + 1 ≤ n := c.1.isLt
  have h : islandTStar n = width c.1 * islandTheta n (c.1.val + 1) := by
    unfold islandTStar width islandK islandTheta
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
  unfold theta
  exact_mod_cast h

private lemma A_pos (n : ℕ) (hn : 0 < n) (j : ℕ) :
    0 < islandA n j := by
  suffices ∀ d, 0 < islandARev n d from this (n - j)
  intro d
  induction d with
  | zero => simp [islandARev]
  | succ d ih =>
    rw [islandARev]
    positivity

private lemma base_pos {n : ℕ} (c : IslandCell n) :
    0 < base c := by
  have ha := A_pos n (Nat.zero_lt_of_lt c.1.isLt) (c.1.val + 1)
  have hb := Nat.choose_pos (ell_le c)
  unfold base
  positivity

private lemma mass_eq {n : ℕ} (c : IslandCell n) :
    (islandCellMass n c : ℝ) = theta c * base c := by
  unfold islandCellMass theta base dep ell
  push_cast
  ring

private lemma mass_pos {n : ℕ} (c : IslandCell n) :
    0 < (islandCellMass n c : ℝ) := by
  rw [mass_eq]
  exact mul_pos (theta_pos c) (base_pos c)

private def child {n : ℕ} (c : IslandCell n) (h : dep c < width c.1)
    (a : ℕ) (ha : a ≤ 1) : IslandCell n :=
  ⟨c.1, ⟨dep c + 1, Nat.succ_lt_succ h⟩,
    ⟨ell c + a, by
      have := ell_le c
      change ell c + a < dep c + 1 + 1
      omega⟩⟩

private def dest {n : ℕ} (c : IslandCell n) : IslandState n :=
  if isGoodEnd n c.1 (ell c) then .omega
  else if _h : 0 < c.1.val then
    .cell (rootCell ⟨c.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.1.isLt⟩)
  else .omega

private lemma fwd_eq {n : ℕ} (c : IslandCell n) (z : IslandState n) :
    islandFwdCond n true c z =
      if h : dep c < width c.1 then
        (if z = .cell (child c h 1 (by decide)) then 2 * base c else 0) +
        (if z = .cell (child c h 0 (by decide)) then 1 * base c else 0)
      else if z = dest c then 4 * base c else 0 := by
  rfl

private lemma fwd_nonneg {n : ℕ} (c : IslandCell n) (z : IslandState n) :
    0 ≤ islandFwdCond n true c z := by
  rw [fwd_eq]
  have hb := base_pos c
  split_ifs <;> positivity

private lemma cond_nonneg {n : ℕ} (c : IslandCell n) (z : IslandState n) :
    0 ≤ islandCond n true (.cell c) z := by
  unfold islandCond
  split
  · exact le_rfl
  · cases z with
    | omega => simpa using fwd_nonneg c IslandState.omega
    | cell d =>
      exact add_nonneg (fwd_nonneg c (.cell d)) (fwd_nonneg d (.cell c))

private lemma offdiag (n : ℕ) :
    ∀ c d, c ≠ d → 0 ≤ islandKilledGenerator n true c d := by
  intro c d h
  simp only [islandKilledGenerator, islandGenerator, Matrix.of_apply,
    IslandState.cell.injEq, if_neg h]
  exact div_nonneg (cond_nonneg c (.cell d)) (mass_pos c).le

private lemma states_sum {n : ℕ} (g : IslandState n → ℝ) :
    (∑ z, g z) = g .omega + ∑ c : IslandCell n, g (.cell c) := by
  let e : Unit ⊕ IslandCell n ≃ IslandState n :=
    { toFun := fun x => match x with
        | Sum.inl () => .omega
        | Sum.inr c => .cell c
      invFun := fun x => match x with
        | .omega => Sum.inl ()
        | .cell c => Sum.inr c
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro x; cases x <;> rfl }
  rw [← Equiv.sum_comp e g, Fintype.sum_sum_type]
  simp [e]

private def extVal {n : ℕ} (H : IslandCell n → ℝ) : IslandState n → ℝ
  | .omega => 1
  | .cell c => H c

private def drag {n : ℕ} (c : IslandCell n) (H : IslandCell n → ℝ) : ℝ :=
  ∑ z, islandCond n true (.cell c) z * (extVal H z - H c)

private def forward {n : ℕ} (c : IslandCell n) (H : IslandCell n → ℝ) : ℝ :=
  ∑ z, islandFwdCond n true c z * (extVal H z - H c)

private def backward {n : ℕ} (c : IslandCell n) (H : IslandCell n → ℝ) : ℝ :=
  ∑ d : IslandCell n, islandFwdCond n true d (.cell c) * (H d - H c)

private lemma drag_split {n : ℕ} (c : IslandCell n) (H : IslandCell n → ℝ) :
    drag c H = forward c H + backward c H := by
  unfold drag forward backward
  rw [states_sum, states_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · simp [islandCond]
  · apply Finset.sum_congr rfl
    intro d _
    by_cases h : c = d
    · subst d
      simp [extVal]
    · simp [islandCond, h, extVal, add_mul]

private lemma generator_eq {n : ℕ} (c : IslandCell n) (H : IslandCell n → ℝ) :
    (∑ d, islandKilledGenerator n true c d * (1 - H d)) =
      -drag c H / (islandCellMass n c : ℝ) := by
  let C := fun z => islandCond n true (.cell c) z
  let m := (islandCellMass n c : ℝ)
  have hentry : ∀ d : IslandCell n,
      islandKilledGenerator n true c d * (1 - H d) =
        (C (.cell d) * (1 - H d) -
          (if d = c then (∑ z, C z) * (1 - H c) else 0)) / m := by
    intro d
    by_cases h : d = c
    · subst d
      have hz : C (.cell c) = 0 := by simp [C, islandCond]
      rw [hz]
      simp only [islandKilledGenerator, islandGenerator, Matrix.of_apply,
        if_true, islandMass, zero_mul, zero_sub, C, m]
      ring
    · simp only [islandKilledGenerator, islandGenerator, Matrix.of_apply,
        IslandState.cell.injEq, if_neg h, if_neg (Ne.symm h), islandMass,
        C, m, sub_zero]
      ring
  simp_rw [hentry]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have he :
      drag c H + (∑ d : IslandCell n, C (.cell d) * (1 - H d)) =
        (∑ z, C z) * (1 - H c) := by
    change (∑ z, C z * (extVal H z - H c)) + _ = _
    rw [Finset.sum_mul, states_sum, states_sum, add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    simp only [extVal]
    ring
  change _ / m = _ / m
  congr 1
  linarith

private lemma row_nonpos (n : ℕ) :
    ∀ c, ∑ d, islandKilledGenerator n true c d ≤ 0 := by
  intro c
  have he := generator_eq c (fun _ => 0)
  simp only [sub_zero, mul_one] at he
  rw [he]
  apply div_nonpos_of_nonpos_of_nonneg _ (mass_pos c).le
  apply neg_nonpos.mpr
  unfold drag
  apply Finset.sum_nonneg
  intro z _
  apply mul_nonneg (cond_nonneg c z)
  cases z <;> simp [extVal]

private def budget (n : ℕ) : ℝ :=
  11520016 / (n : ℝ) ^ 2

private def tilt {n : ℕ} (c : IslandCell n) : ℝ :=
  2 * Real.exp ((3 / 100 : ℝ) * dep c - (ell c : ℝ) / 20 -
    (width c.1 : ℝ) / 1200)

private def cushion {n : ℕ} (c : IslandCell n) : ℝ :=
  (16 / (n : ℝ) ^ 2) * (1 / 2 : ℝ) ^ dep c

private def rate (n : ℕ) : ℝ :=
  2 * (n : ℝ) / (islandTStar n : ℝ)

private def phase {n : ℕ} (c : IslandCell n) : ℝ :=
  ((n : ℝ) / 4) *
    ((dep c : ℝ) / (width c.1 : ℝ) - ((c.1.val : ℝ) + 1))

private def timer {n : ℕ} (t : ℝ) (c : IslandCell n) : ℝ :=
  Real.exp (rate n * t + phase c)

private def barrier {n : ℕ} (t : ℝ) (c : IslandCell n) : ℝ :=
  (c.1.val : ℝ) * budget n + tilt c + cushion c + timer t c

private lemma budget_nonneg (n : ℕ) : 0 ≤ budget n := by
  unfold budget
  positivity

private lemma budget_le {n : ℕ} (hn : 4000 ≤ n) : budget n ≤ 1 := by
  have hn' : (4000 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  unfold budget
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)]
  nlinarith [sq_nonneg ((n : ℝ) - 4000)]

private lemma tilt_pos {n : ℕ} (c : IslandCell n) : 0 < tilt c := by
  unfold tilt
  positivity

private lemma cushion_nonneg {n : ℕ} (c : IslandCell n) : 0 ≤ cushion c := by
  unfold cushion
  positivity

private lemma rate_nonneg (n : ℕ) : 0 ≤ rate n := by
  unfold rate
  positivity

private lemma timer_pos {n : ℕ} (t : ℝ) (c : IslandCell n) : 0 < timer t c :=
  Real.exp_pos _

private lemma barrier_nonneg {n : ℕ} (t : ℝ) (c : IslandCell n) :
    0 ≤ barrier t c := by
  unfold barrier
  exact add_nonneg
    (add_nonneg
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (budget_nonneg n))
        (tilt_pos c).le)
      (cushion_nonneg c))
    (timer_pos t c).le

private lemma exp_upper (x y : ℝ) (hy : 0 ≤ y) (h : 1 ≤ (1 - x) * y) :
    Real.exp x ≤ y := by
  have hx : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  calc
    Real.exp x = Real.exp x * 1 := by ring
    _ ≤ Real.exp x * ((1 - x) * y) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ ≤ Real.exp x * (Real.exp (-x) * y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hy)
        (Real.exp_pos _).le
    _ = y := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma exp_decay {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 1 / x := by
  apply exp_upper _ _ (by positivity)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hx]
  linarith

private lemma root_small {n : ℕ} (i : Fin n) :
    tilt (rootCell i) + cushion (rootCell i) ≤ budget n := by
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hw : (n : ℝ) ≤ width i := by exact_mod_cast width_ge i
  have he : Real.exp (-(width i : ℝ) / 1200) ≤ (2400 / (n : ℝ)) ^ 2 := by
    have h1 : Real.exp (-(width i : ℝ) / 2400) ≤ 2400 / (n : ℝ) := by
      calc
        Real.exp (-(width i : ℝ) / 2400)
            ≤ Real.exp (-((n : ℝ) / 2400)) := by
              apply Real.exp_le_exp.mpr
              linarith
        _ ≤ 1 / ((n : ℝ) / 2400) := exp_decay (by positivity)
        _ = 2400 / (n : ℝ) := by ring
    rw [show -(width i : ℝ) / 1200 =
      -(width i : ℝ) / 2400 + -(width i : ℝ) / 2400 by ring, Real.exp_add]
    rw [sq]
    exact mul_le_mul h1 h1 (Real.exp_pos _).le (by positivity)
  change 2 * Real.exp ((3 / 100 : ℝ) * (0 : ℕ) - ((0 : ℕ) : ℝ) / 20 -
      (width i : ℝ) / 1200) +
      16 / (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 0 ≤ 11520016 / (n : ℝ) ^ 2
  norm_num
  have he' : Real.exp (-((width i : ℝ) / 1200)) ≤
      (2400 / (n : ℝ)) ^ 2 := by
    simpa only [neg_div] using he
  calc
    _ ≤ 2 * (2400 / (n : ℝ)) ^ 2 + 16 / (n : ℝ) ^ 2 := by
      linarith
    _ = _ := by ring

private lemma terminal_cases {n : ℕ} (d : IslandCell n) :
    (dest d = .omega ∧
      (d.1.val = 0 ∨ 12 * ell d ≤ 7 * width d.1)) ∨
    (∃ j : Fin n, dest d = .cell (rootCell j) ∧
      d.1.val = j.val + 1 ∧ 7 * width d.1 < 12 * ell d) := by
  by_cases h : d.1.val = 0 ∨ 12 * ell d ≤ 7 * width d.1
  · left
    refine ⟨?_, h⟩
    simp [dest, isGoodEnd, width] at h ⊢
    intro h0 hlt
    exact (hlt.not_ge (h.resolve_left h0)).elim
  · have hp : 0 < d.1.val := by omega
    let j : Fin n := ⟨d.1.val - 1, by omega⟩
    right
    refine ⟨j, ?_, ?_, by omega⟩
    · have hg : isGoodEnd n d.1 (ell d) = false := by
        simp [isGoodEnd, ← show islandK n (d.1.val + 1) = width d.1 from rfl] at *
        omega
      simp [dest, hg, hp, j]
    · change d.1.val = d.1.val - 1 + 1
      omega

private lemma terminal_timer {n : ℕ} (t : ℝ) (d : IslandCell n)
    (hd : dep d = width d.1) (j : Fin n) (hj : d.1.val = j.val + 1) :
    timer t d = timer t (rootCell j) := by
  have hw : (width d.1 : ℝ) ≠ 0 := by
    exact_mod_cast (width_pos d.1).ne'
  unfold timer phase
  rw [hd, div_self hw]
  simp only [rootCell, dep, Nat.cast_zero, zero_div, hj, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

private lemma terminal_tilt_good {n : ℕ} (d : IslandCell n)
    (hd : dep d = width d.1) (hg : 12 * ell d ≤ 7 * width d.1) :
    2 ≤ tilt d := by
  have hg' : 12 * (ell d : ℝ) ≤ 7 * (width d.1 : ℝ) := by exact_mod_cast hg
  unfold tilt
  rw [hd]
  have he : 1 ≤ Real.exp ((3 / 100 : ℝ) * (width d.1 : ℝ) -
      (ell d : ℝ) / 20 - (width d.1 : ℝ) / 1200) := by
    apply Real.one_le_exp
    linarith
  linarith

private lemma terminal_tilt_bad {n : ℕ} (d : IslandCell n)
    (hd : dep d = width d.1) (hg : 7 * width d.1 < 12 * ell d) :
    tilt d ≤ 2 := by
  have hg' : 7 * (width d.1 : ℝ) < 12 * (ell d : ℝ) := by exact_mod_cast hg
  unfold tilt
  rw [hd]
  have he : Real.exp ((3 / 100 : ℝ) * (width d.1 : ℝ) -
      (ell d : ℝ) / 20 - (width d.1 : ℝ) / 1200) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    linarith
  linarith

private lemma cushion_le_root {n : ℕ} (d : IslandCell n) (j : Fin n) :
    cushion d ≤ cushion (rootCell j) := by
  have hp : (1 / 2 : ℝ) ^ dep d ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  change 16 / (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ dep d ≤
    16 / (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 0
  rw [pow_zero]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

private lemma terminal_drop {n : ℕ} (t : ℝ) (ht : 0 ≤ t)
    (d : IslandCell n) (hd : dep d = width d.1) :
    extVal (barrier t) (dest d) - barrier t d ≤ -tilt d / 2 - cushion d := by
  rcases terminal_cases d with ⟨hz, hg⟩ | ⟨j, hz, hj, _⟩
  · rw [hz]
    change 1 - barrier t d ≤ _
    have hb := mul_nonneg (Nat.cast_nonneg (α := ℝ) d.1.val) (budget_nonneg n)
    have hp := tilt_pos d
    have hq := timer_pos t d
    unfold barrier
    rcases hg with hi | hg
    · have hc : 1 ≤ timer t d := by
        have hw : (width d.1 : ℝ) ≠ 0 := by
          exact_mod_cast (width_pos d.1).ne'
        unfold timer phase
        rw [hd, div_self hw, hi]
        apply Real.one_le_exp
        simpa using mul_nonneg (rate_nonneg n) ht
      linarith
    · linarith [terminal_tilt_good d hd hg]
  · rw [hz]
    change barrier t (rootCell j) - barrier t d ≤ _
    have hs := root_small j
    have ht' := terminal_timer t d hd j hj
    have hp := tilt_pos d
    have hj' : (d.1.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast hj
    unfold barrier
    change (j.val : ℝ) * budget n + _ + _ + _ - _ ≤ _
    rw [hj', add_mul, one_mul]
    linarith

private lemma terminal_rise {n : ℕ} (hn : 4000 ≤ n) (t : ℝ)
    (d : IslandCell n) (hd : dep d = width d.1)
    (j : Fin n) (hj : d.1.val = j.val + 1)
    (hg : 7 * width d.1 < 12 * ell d) :
    barrier t d - barrier t (rootCell j) ≤ 3 := by
  have ht' := terminal_timer t d hd j hj
  have hp := terminal_tilt_bad d hd hg
  have hq := tilt_pos (rootCell j)
  have hc := cushion_le_root d j
  have hb := budget_le hn
  have hj' : (d.1.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast hj
  unfold barrier
  change _ - ((j.val : ℝ) * budget n + _ + _ + _) ≤ _
  rw [hj', add_mul, one_mul]
  linarith

private lemma child_tilt {n : ℕ} (c : IslandCell n) (h : dep c < width c.1)
    (a : ℕ) (ha : a ≤ 1) :
    tilt (child c h a ha) =
      tilt c * Real.exp (3 / 100 - (a : ℝ) / 20) := by
  unfold tilt
  change 2 * Real.exp ((3 / 100 : ℝ) * ((dep c + 1 : ℕ) : ℝ) -
      ((ell c + a : ℕ) : ℝ) / 20 - (width c.1 : ℝ) / 1200) = _
  rw [mul_assoc, ← Real.exp_add]
  push_cast
  congr 2
  ring

private lemma child_cushion {n : ℕ} (c : IslandCell n)
    (h : dep c < width c.1) (a : ℕ) (ha : a ≤ 1) :
    cushion (child c h a ha) = cushion c / 2 := by
  change 16 / (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (dep c + 1) =
    (16 / (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ dep c) / 2
  rw [pow_succ]
  ring

private lemma child_timer {n : ℕ} (t : ℝ) (c : IslandCell n)
    (h : dep c < width c.1) (a : ℕ) (ha : a ≤ 1) :
    timer t (child c h a ha) =
      timer t c * Real.exp ((n : ℝ) / 4 / (width c.1 : ℝ)) := by
  unfold timer phase
  rw [← Real.exp_add]
  change Real.exp (rate n * t + (n : ℝ) / 4 *
      (((dep c + 1 : ℕ) : ℝ) / (width c.1 : ℝ) - ((c.1.val : ℝ) + 1))) = _
  push_cast
  congr 1
  ring

private lemma timer_factor {n : ℕ} (c : IslandCell n) :
    Real.exp ((n : ℝ) / 4 / (width c.1 : ℝ)) ≤
      1 + rate n * theta c / 3 := by
  let x := (n : ℝ) / 4 / (width c.1 : ℝ)
  have hw : 0 < (width c.1 : ℝ) := by exact_mod_cast width_pos c.1
  have hn : (n : ℝ) ≤ width c.1 := by exact_mod_cast width_ge c.1
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 / 4 := by
    unfold x
    rw [div_le_iff₀ hw]
    linarith
  have hs : rate n * theta c / 3 = 8 / 3 * x := by
    have ht := theta_pos c
    unfold rate x
    rw [scale_eq c]
    field_simp
    <;> ring
  rw [hs]
  change Real.exp x ≤ _
  apply exp_upper _ _ (by positivity)
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]

private lemma child_gain {n : ℕ} (t : ℝ) (c : IslandCell n)
    (h : dep c < width c.1) (a : ℕ) (ha : a ≤ 1) (q : ℝ)
    (hq : Real.exp (3 / 100 - (a : ℝ) / 20) ≤ q) :
    barrier t (child c h a ha) - barrier t c ≤
      (q - 1) * tilt c - cushion c / 2 + rate n * theta c / 3 * timer t c := by
  have ht := mul_le_mul_of_nonneg_left hq (tilt_pos c).le
  have hu := mul_le_mul_of_nonneg_left (timer_factor c) (timer_pos t c).le
  unfold barrier
  rw [child_tilt, child_cushion, child_timer]
  change (c.1.val : ℝ) * budget n + _ + _ + _ - _ ≤ _
  linarith

private lemma parent_gain {n : ℕ} (t : ℝ) (d : IslandCell n)
    (h : dep d < width d.1) (a : ℕ) (ha : a ≤ 1) :
    barrier t d - barrier t (child d h a ha) ≤
      tilt (child d h a ha) / 49 + cushion (child d h a ha) := by
  have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  have he : Real.exp (3 / 100 - (a : ℝ) / 20) ≥ 49 / 50 := by
    have he' := Real.add_one_le_exp (3 / 100 - (a : ℝ) / 20)
    linarith
  have hs := mul_le_mul_of_nonneg_left he (tilt_pos d).le
  have he' : 1 ≤ Real.exp ((n : ℝ) / 4 / (width d.1 : ℝ)) :=
    Real.one_le_exp (by positivity)
  have ht := mul_le_mul_of_nonneg_left he' (timer_pos t d).le
  unfold barrier
  rw [child_tilt, child_cushion, child_timer]
  change _ - ((d.1.val : ℝ) * budget n + _ + _ + _) ≤ _
  linarith

private lemma forward_le {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (c : IslandCell n) :
    forward c (barrier t) ≤
      base c * (rate n * theta c * timer t c - tilt c / 196 -
        5 / 4 * cushion c) := by
  have hb := (base_pos c).le
  have hp := (tilt_pos c).le
  have hc := cushion_nonneg c
  by_cases h : dep c < width c.1
  · have hl := child_gain t c h 1 (by decide) (50 / 51)
      (by apply exp_upper <;> norm_num)
    have hr := child_gain t c h 0 (by decide) (100 / 97)
      (by apply exp_upper <;> norm_num)
    have hsum :
        2 * (barrier t (child c h 1 (by decide)) - barrier t c) +
          (barrier t (child c h 0 (by decide)) - barrier t c) ≤
        rate n * theta c * timer t c - tilt c / 196 - 5 / 4 * cushion c := by
      linarith
    have hf : forward c (barrier t) =
        base c * (2 * (barrier t (child c h 1 (by decide)) - barrier t c) +
          (barrier t (child c h 0 (by decide)) - barrier t c)) := by
      unfold forward
      simp_rw [fwd_eq, dif_pos h, add_mul, ite_mul, zero_mul]
      rw [Finset.sum_add_distrib]
      simp [extVal]
      <;> ring
    rw [hf]
    exact mul_le_mul_of_nonneg_left hsum hb
  · have hd : dep c = width c.1 := le_antisymm (dep_le c) (le_of_not_gt h)
    have he := terminal_drop t ht c hd
    have hu := mul_nonneg
      (mul_nonneg (rate_nonneg n) (theta_pos c).le) (timer_pos t c).le
    have hf : forward c (barrier t) =
        base c * (4 * (extVal (barrier t) (dest c) - barrier t c)) := by
      unfold forward
      simp_rw [fwd_eq, dif_neg h, ite_mul, zero_mul]
      simp
      <;> ring
    rw [hf]
    apply mul_le_mul_of_nonneg_left _ hb
    linarith

private lemma choose_step (k l a : ℕ) (ha : a ≤ 1) :
    Nat.choose k l ≤ Nat.choose (k + 1) (l + a) := by
  rcases Nat.eq_zero_or_pos a with h | h
  · subst a
    cases l with
    | zero => simp
    | succ l =>
      simp only [Nat.add_zero, Nat.choose_succ_succ]
      first
      | exact Nat.le_add_left _ _
      | exact Nat.le_add_right _ _
  · have : a = 1 := by omega
    subst a
    rw [Nat.choose_succ_succ]
    omega

private lemma child_base {n : ℕ} (d : IslandCell n)
    (h : dep d < width d.1) (a : ℕ) (ha : a ≤ 1) :
    16 * base d ≤ base (child d h a ha) := by
  have hc : (Nat.choose (dep d) (ell d) : ℝ) ≤
      (Nat.choose (dep d + 1) (ell d + a) : ℝ) := by
    exact_mod_cast choose_step (dep d) (ell d) a ha
  let A := (islandA n (d.1.val + 1) : ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  change 16 * (A * (Nat.choose (dep d) (ell d) : ℝ) * 16 ^ dep d) ≤
    A * (Nat.choose (dep d + 1) (ell d + a) : ℝ) * 16 ^ (dep d + 1)
  rw [pow_succ]
  calc
    _ = A * (Nat.choose (dep d) (ell d) : ℝ) * (16 ^ dep d * 16) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc hA) (by positivity)

private lemma cell_ext {n : ℕ} (c d : IslandCell n)
    (hi : c.1 = d.1) (hk : dep c = dep d) (hl : ell c = ell d) :
    c = d := by
  obtain ⟨i, k, l⟩ := c
  obtain ⟨j, k', l'⟩ := d
  change i = j at hi
  subst j
  change k.val = k'.val at hk
  have hk' := Fin.ext hk
  subst k'
  change l.val = l'.val at hl
  have hl' := Fin.ext hl
  subst l'
  rfl

private lemma sparse_sum {α : Type} [Fintype α] {f : α → ℝ}
    {p : α → Prop} {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ x, ¬p x → f x = 0)
    (hu : ∀ x y, p x → p y → x = y)
    (hle : ∀ x, p x → f x ≤ b) :
    ∑ x, f x ≤ b := by
  classical
  by_cases h : ∃ x, p x
  · obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single x]
    · exact hle x hx
    · intro y _ hne
      exact hs y (fun hy => hne (hu y x hy hx))
    · simp
  · have hz : ∀ x, f x = 0 := fun x => hs x (fun hx => h ⟨x, hx⟩)
    simpa [hz] using hb

private def parentPart {n : ℕ} (t : ℝ) (c : IslandCell n)
    (a : ℕ) (ha : a ≤ 1) (w : ℝ) (d : IslandCell n) : ℝ :=
  if h : dep d < width d.1 then
    if c = child d h a ha then w * base d * (barrier t d - barrier t c)
    else 0
  else 0

private lemma parentPart_le {n : ℕ} (t : ℝ) (c : IslandCell n)
    (a : ℕ) (ha : a ≤ 1) (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 2) :
    (∑ d, parentPart t c a ha w d) ≤
      base c * ((tilt c / 49 + cushion c) / 8) := by
  have hb := (base_pos c).le
  have hp := (tilt_pos c).le
  have hc := cushion_nonneg c
  refine sparse_sum
    (p := fun d : IslandCell n =>
      d.1 = c.1 ∧ dep d + 1 = dep c ∧ ell d + a = ell c)
    (by positivity) ?_ ?_ ?_
  · intro d hd
    unfold parentPart
    split
    next h =>
      split
      next he =>
        exfalso
        apply hd
        rw [he]
        exact ⟨rfl, rfl, rfl⟩
      next => rfl
    next => rfl
  · intro d e hd he
    apply cell_ext d e
    · exact hd.1.trans he.1.symm
    · omega
    · omega
  · intro d _
    unfold parentPart
    split
    next h =>
      split
      next he =>
        have h1 : barrier t d - barrier t c ≤ tilt c / 49 + cushion c := by
          rw [he]
          exact parent_gain t d h a ha
        have hd := (base_pos d).le
        have h2 : w * base d ≤ base c / 8 := by
          have h3 := child_base d h a ha
          rw [← he] at h3
          linarith [mul_le_mul_of_nonneg_right hw' hd]
        calc
          _ ≤ w * base d * (tilt c / 49 + cushion c) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hw hd)
          _ ≤ base c / 8 * (tilt c / 49 + cushion c) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by ring
      next => positivity
    next => positivity

private def crossPart {n : ℕ} (t : ℝ) (c d : IslandCell n) : ℝ :=
  if dep d < width d.1 then 0
  else if IslandState.cell c = dest d then
    4 * base d * (barrier t d - barrier t c)
  else 0

private def toll {n : ℕ} (i : Fin n) (d : IslandCell n) : ℝ :=
  if d.1.val = i.val + 1 ∧ dep d = width d.1 then 12 * base d else 0

private lemma toll_nonneg {n : ℕ} (i : Fin n) (d : IslandCell n) :
    0 ≤ toll i d := by
  have := base_pos d
  unfold toll
  split <;> positivity

private lemma A_step {n : ℕ} (i j : Fin n) (hj : j.val = i.val + 1) :
    islandA n (i.val + 1) =
      n ^ 2 * 32 ^ width j * islandA n (j.val + 1) := by
  unfold islandA
  have hd : n - (i.val + 1) = n - (j.val + 1) + 1 := by omega
  have he : n - (n - (j.val + 1)) = j.val + 1 := by omega
  rw [hd, islandARev, he]
  rfl

private lemma choose_sum (m : ℕ) :
    (∑ l : Fin (m + 1), (Nat.choose m l.val : ℝ)) = 2 ^ m := by
  rw [Fin.sum_univ_eq_sum_range (fun l => (Nat.choose m l : ℝ))]
  simpa [one_add_one_eq_two] using (add_pow (1 : ℝ) 1 m).symm

private lemma toll_sum {n : ℕ} (i : Fin n) :
    (∑ d, toll i d) ≤ base (rootCell i) * cushion (rootCell i) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hb := (base_pos (rootCell i)).le
  have hc := cushion_nonneg (rootCell i)
  rw [Fintype.sum_sigma]
  refine sparse_sum (p := fun j : Fin n => j.val = i.val + 1)
    (mul_nonneg hb hc) ?_ ?_ ?_
  · intro j hj
    apply Finset.sum_eq_zero
    intro d _
    simp [toll, hj]
  · intro j k hj hk
    exact Fin.ext (hj.trans hk.symm)
  · intro j hj
    rw [Fintype.sum_sigma]
    refine sparse_sum (p := fun k : Fin (width j + 1) => k.val = width j)
      (mul_nonneg hb hc) ?_ ?_ ?_
    · intro k hk
      apply Finset.sum_eq_zero
      intro l _
      simp [toll, dep, hk]
    · intro k l hk hl
      exact Fin.ext (hk.trans hl.symm)
    · intro k hk
      change (∑ l : Fin (k.val + 1),
        if j.val = i.val + 1 ∧ k.val = width j then
          12 * ((islandA n (j.val + 1) : ℝ) *
            (Nat.choose k.val l.val : ℝ) * (16 : ℝ) ^ k.val)
        else 0) ≤ _
      simp only [if_pos (And.intro hj hk)]
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
        choose_sum, hk]
      have ha : (islandA n (i.val + 1) : ℝ) =
          (n : ℝ) ^ 2 * (32 : ℝ) ^ width j *
            (islandA n (j.val + 1) : ℝ) := by
        exact_mod_cast A_step i j hj
      have hroot : base (rootCell i) = (islandA n (i.val + 1) : ℝ) := by
        simp [base, rootCell, dep, ell]
      have hbuf : cushion (rootCell i) = 16 / (n : ℝ) ^ 2 := by
        simp [cushion, rootCell, dep]
      rw [hroot, hbuf, ha]
      have hpow : (2 : ℝ) ^ width j * 16 ^ width j = 32 ^ width j := by
        rw [← mul_pow]
        norm_num
      let A := (islandA n (j.val + 1) : ℝ)
      have hA : 0 ≤ A := by unfold A; positivity
      calc
        _ = 12 * (A * (32 : ℝ) ^ width j) := by
          rw [← hpow]
          unfold A
          ring
        _ ≤ 16 * (A * (32 : ℝ) ^ width j) := by
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by
          unfold A
          field_simp
          <;> ring

private lemma crossPart_le {n : ℕ} (hn : 4000 ≤ n) (t : ℝ)
    (c : IslandCell n) :
    (∑ d, crossPart t c d) ≤ base c * cushion c := by
  by_cases h : ∃ i : Fin n, c = rootCell i
  · obtain ⟨i, rfl⟩ := h
    apply le_trans _ (toll_sum i)
    apply Finset.sum_le_sum
    intro d _
    unfold crossPart
    split
    next => exact toll_nonneg i d
    next hd =>
      have hd' : dep d = width d.1 := le_antisymm (dep_le d) (le_of_not_gt hd)
      split
      next he =>
        rcases terminal_cases d with ⟨hz, _⟩ | ⟨j, hz, hj, hg⟩
        · rw [hz] at he
          contradiction
        · rw [hz] at he
          have hij : i = j := by
            have hcell := IslandState.cell.inj he
            exact congrArg Sigma.fst hcell
          subst j
          have hr := terminal_rise hn t d hd' i hj hg
          unfold toll
          rw [if_pos ⟨hj, hd'⟩]
          have hb := (base_pos d).le
          linarith [mul_le_mul_of_nonneg_left hr hb]
      next => exact toll_nonneg i d
  · have hz : ∀ d, crossPart t c d = 0 := by
      intro d
      unfold crossPart
      split
      next => rfl
      next =>
        split
        next he =>
          rcases terminal_cases d with ⟨hz, _⟩ | ⟨j, hz, _, _⟩
          · rw [hz] at he
            contradiction
          · rw [hz] at he
            exact (h ⟨j, IslandState.cell.inj he⟩).elim
        next => rfl
    simp only [hz, Finset.sum_const_zero]
    exact mul_nonneg (base_pos c).le (cushion_nonneg c)

private lemma backward_eq {n : ℕ} (t : ℝ) (c : IslandCell n) :
    backward c (barrier t) =
      (∑ d, parentPart t c 1 (by decide) 2 d) +
      (∑ d, parentPart t c 0 (by decide) 1 d) +
      ∑ d, crossPart t c d := by
  unfold backward
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [fwd_eq]
  by_cases h : dep d < width d.1
  · simp only [dif_pos h, parentPart, crossPart, if_pos h,
      IslandState.cell.injEq, add_mul, ite_mul, zero_mul, add_zero]
  · simp only [dif_neg h, parentPart, crossPart, if_neg h,
      ite_mul, zero_mul, zero_add]

private lemma backward_le {n : ℕ} (hn : 4000 ≤ n) (t : ℝ)
    (c : IslandCell n) :
    backward c (barrier t) ≤
      base c * (tilt c / 196 + 5 / 4 * cushion c) := by
  rw [backward_eq]
  have hl := parentPart_le t c 1 (by decide) 2 (by norm_num) (by norm_num)
  have hr := parentPart_le t c 0 (by decide) 1 (by norm_num) (by norm_num)
  have hx := crossPart_le hn t c
  linarith

private lemma barrier_drift {n : ℕ} (hn : 4000 ≤ n) (t : ℝ) (ht : 0 ≤ t)
    (c : IslandCell n) :
    0 ≤ (∑ d, islandKilledGenerator n true c d * (1 - barrier t d)) +
      rate n * timer t c := by
  have hf := forward_le t ht c
  have hb := backward_le hn t c
  have h : drag c (barrier t) ≤ rate n * timer t c * (islandCellMass n c : ℝ) := by
    rw [drag_split, mass_eq]
    linarith
  rw [generator_eq, neg_div]
  have h' := (div_le_iff₀ (mass_pos c)).mpr h
  linarith

private lemma sum_deriv {α : Type} (s : Finset α) (f : α → ℝ → ℝ)
    (g : α → ℝ) (x : ℝ) (h : ∀ a, HasDerivAt (f a) (g a) x) :
    HasDerivAt (fun y => ∑ a ∈ s, f a y) (∑ a ∈ s, g a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

private lemma product_sum {V : Type} [Fintype V]
    (A B : Matrix V V ℝ) (x : V) (v w : V → ℝ) :
    (∑ y, ((A * B) x y * v y + A x y * w y)) =
      ∑ z, A x z * ((∑ y, B z y * v y) + w z) := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.sum_add_distrib,
    mul_add, Finset.mul_sum, mul_assoc]
  congr 1
  exact Finset.sum_comm

private lemma compare {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hoff : ∀ x y, x ≠ y → 0 ≤ M x y)
    (T : ℝ) (hT : 0 ≤ T) (x : V)
    (u du : ℝ → V → ℝ)
    (hd : ∀ s y, HasDerivAt (fun r => u r y) (du s y) s)
    (hs : ∀ s, s ∈ Set.Icc 0 T → ∀ y,
      0 ≤ (∑ z, M y z * u s z) + du s y)
    (he : ∀ y, u T y ≤ 1) :
    u 0 x ≤ ∑ y, matExp (T • M) x y := by
  let F : ℝ → ℝ := fun s => ∑ y, matExp (s • M) x y * u s y
  let D : ℝ → ℝ := fun s =>
    ∑ y, ((matExp (s • M) * M) x y * u s y + matExp (s • M) x y * du s y)
  have hder : ∀ s, HasDerivAt F (D s) s := by
    intro s
    unfold F D
    apply sum_deriv Finset.univ
      (fun y r => matExp (r • M) x y * u r y)
      (fun y => (matExp (s • M) * M) x y * u s y + matExp (s • M) x y * du s y) s
    intro y
    exact (hasDerivAt_matExp_smul M s x y).2.mul (hd s y)
  have hmono : MonotoneOn F (Set.Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · exact (continuous_iff_continuousAt.mpr
        (fun s => (hder s).continuousAt)).continuousOn
    · intro s _
      exact (hder s).differentiableAt.differentiableWithinAt
    · intro s hsin
      have hs' : s ∈ Set.Icc 0 T := interior_subset hsin
      rw [(hder s).deriv]
      unfold D
      rw [product_sum]
      apply Finset.sum_nonneg
      intro y _
      exact mul_nonneg (matExp_nonneg_of_offdiag M hoff s hs'.1 x y) (hs s hs' y)
  have h0 : F 0 = u 0 x := by
    simp [F, matExp_zero, Matrix.one_apply]
  calc
    u 0 x = F 0 := h0.symm
    _ ≤ F T := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    _ ≤ ∑ y, matExp (T • M) x y := by
      unfold F
      apply Finset.sum_le_sum
      intro y _
      simpa using mul_le_mul_of_nonneg_left (he y)
        (matExp_nonneg_of_offdiag M hoff T hT x y)

private lemma barrier_deriv {n : ℕ} (T s : ℝ) (c : IslandCell n) :
    HasDerivAt (fun r => 1 - barrier (T - r) c)
      (rate n * timer (T - s) c) s := by
  have h := (((hasDerivAt_id' s).const_sub T).const_mul (rate n)).add_const (phase c)
  have h' := (h.exp.const_add
    ((c.1.val : ℝ) * budget n + tilt c + cushion c)).const_sub (1 : ℝ)
  unfold barrier timer
  convert h' using 1
  <;> ring

private lemma survival_lower {n : ℕ} (hn : 4000 ≤ n) (T : ℝ) (hT : 0 ≤ T)
    (x : IslandCell n) :
    1 - barrier T x ≤
      ∑ y, matExp (T • islandKilledGenerator n true) x y := by
  have h := compare (islandKilledGenerator n true) (offdiag n) T hT x
    (fun s y => 1 - barrier (T - s) y)
    (fun s y => rate n * timer (T - s) y)
    (fun s y => barrier_deriv T s y)
    (by
      intro s hs y
      exact barrier_drift hn (T - s) (sub_nonneg.mpr hs.2) y)
    (by
      intro y
      exact sub_le_self _ (barrier_nonneg (T - T) y))
  simpa using h

private def finalTime (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) * (islandTStar n : ℝ) / 10

private lemma finalTime_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ finalTime n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h' : 0 ≤ (n : ℝ) - 1 := by linarith
  unfold finalTime
  positivity

private lemma timer_final {n : ℕ} (i : Fin n) (hi : i.val + 1 = n) :
    timer (finalTime n) (rootCell i) ≤ 20 / (n : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hs : 0 < (islandTStar n : ℝ) := by
    unfold islandTStar
    rw [Nat.cast_mul]
    exact mul_pos hn (by positivity)
  have hi' : (i.val : ℝ) + 1 = n := by exact_mod_cast hi
  have he : rate n * finalTime n + phase (rootCell i) =
      2 * (n : ℝ) * ((n : ℝ) - 1) / 10 - (n : ℝ) ^ 2 / 4 := by
    unfold rate finalTime phase
    change 2 * (n : ℝ) / (islandTStar n : ℝ) *
      (((n : ℝ) - 1) * (islandTStar n : ℝ) / 10) +
      (n : ℝ) / 4 * (((0 : ℕ) : ℝ) / (width i : ℝ) - ((i.val : ℝ) + 1)) = _
    rw [Nat.cast_zero, zero_div, hi']
    field_simp
    <;> ring
  unfold timer
  rw [he]
  calc
    _ ≤ Real.exp (-((n : ℝ) / 20)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (n : ℝ)]
    _ ≤ 1 / ((n : ℝ) / 20) := exp_decay (by positivity)
    _ = _ := by ring

private lemma barrier_final {n : ℕ} (i : Fin n) (hi : i.val + 1 = n) :
    barrier (finalTime n) (rootCell i) ≤ 11520036 / (n : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hi' : (i.val : ℝ) + 1 = n := by exact_mod_cast hi
  have hb := root_small i
  have ht := timer_final i hi
  unfold barrier
  change (i.val : ℝ) * budget n + _ + _ + _ ≤ _
  calc
    _ ≤ ((i.val : ℝ) + 1) * budget n + 20 / (n : ℝ) := by
      linarith
    _ = 11520036 / (n : ℝ) := by
      rw [hi']
      unfold budget
      field_simp
      <;> ring

private lemma survival_bounds (n : ℕ) (hn : 4000 ≤ n) :
    1 - 11520036 / (n : ℝ) ≤
      islandSurvProb n (by omega) true
        (((n : ℝ) - 1) * (islandTStar n : ℝ) / 10) ∧
    islandSurvProb n (by omega) true
        (((n : ℝ) - 1) * (islandTStar n : ℝ) / 10) ≤ 1 := by
  let i : Fin n := ⟨n - 1, by omega⟩
  have hi : i.val + 1 = n := by
    change n - 1 + 1 = n
    omega
  have ht := finalTime_nonneg (n := n) (by omega)
  change 1 - 11520036 / (n : ℝ) ≤
      (∑ y, matExp (finalTime n • islandKilledGenerator n true) (rootCell i) y) ∧
    (∑ y, matExp (finalTime n • islandKilledGenerator n true) (rootCell i) y) ≤ 1
  constructor
  · exact le_trans (sub_le_sub_left (barrier_final i hi) 1)
      (survival_lower hn (finalTime n) ht (rootCell i))
  · exact matExp_row_sum_le_one (islandKilledGenerator n true)
      (offdiag n) (row_nonpos n) (finalTime n) ht (rootCell i)

end

end SlowProof

/-- **Lemma 4.4 (`lem:slow`):** For the second weight (`useSecond = true`),
`P_{o_n}(T_ω > (n - 1) t_* / 10) → 1` as `n → ∞`. -/
theorem lem_slow :
    Filter.Tendsto
      (fun n : ℕ =>
        if h : 2 ≤ n then
          islandSurvProb n (Nat.lt_of_lt_of_le Nat.two_pos h) true (((n : ℝ) - 1) * (islandTStar n : ℝ) / 10)
        else 0)
      Filter.atTop (𝓝 1) := by
  have hz : Filter.Tendsto (fun n : ℕ => 11520036 / (n : ℝ))
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Filter.Tendsto (fun n : ℕ => 1 - 11520036 / (n : ℝ))
      Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl
    (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4000] with n hn
    have h : 2 ≤ n := by omega
    rw [dif_pos h]
    exact (SlowProof.survival_bounds n hn).1
  · filter_upwards [Filter.eventually_ge_atTop 4000] with n hn
    have h : 2 ≤ n := by omega
    rw [dif_pos h]
    exact (SlowProof.survival_bounds n hn).2

end HeatKernelQI

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatKernelQI.Defs
public import HeatKernelQI.FiniteMarkov
public import HeatKernelQI.IslandMass
public import HeatKernelQI.IslandFast
public import HeatKernelQI.IslandSlow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace HeatKernelQI

noncomputable section

private lemma pg_sum_deriv {ι : Type} (s : Finset ι)
    (f : ι → ℝ → ℝ) (d : ι → ℝ) (r : ℝ)
    (h : ∀ i, HasDerivAt (f i) (d i) r) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, d i) r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (hasDerivAt_const r (0 : ℝ))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

private lemma pg_subsolution {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hoff : ∀ x y, x ≠ y → 0 ≤ M x y)
    (F D : ℝ → V → ℝ)
    (hd : ∀ r y, HasDerivAt (fun a => F a y) (D r y) r)
    (hle : ∀ r, 0 ≤ r → ∀ y, D r y ≤ ∑ z, M y z * F r z)
    (t : ℝ) (ht : 0 ≤ t) (x : V) :
    F t x ≤ ∑ y, matExp (t • M) x y * F 0 y := by
  let f : ℝ → ℝ := fun r => ∑ y, matExp (r • M) x y * F (t - r) y
  let d : ℝ → ℝ := fun r =>
    ∑ y, ((matExp (r • M) * M) x y * F (t - r) y -
      matExp (r • M) x y * D (t - r) y)
  have hder (r : ℝ) : HasDerivAt f (d r) r := by
    apply pg_sum_deriv Finset.univ
      (fun y a => matExp (a • M) x y * F (t - a) y)
      (fun y => (matExp (r • M) * M) x y * F (t - r) y -
        matExp (r • M) x y * D (t - r) y)
    intro y
    have hc := (hd (t - r) y).comp r
      ((hasDerivAt_const r t).sub (hasDerivAt_id' r))
    convert ((hasDerivAt_matExp_smul M r x y).2.mul hc) using 1 <;>
      first | rfl | (simp [Function.comp_def] <;> ring)
  have hpos (r : ℝ) (hr : r ∈ Set.Icc 0 t) : 0 ≤ d r := by
    dsimp only [d]
    rw [Finset.sum_sub_distrib]
    apply sub_nonneg.mpr
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro y _
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (hle (t - r) (sub_nonneg.mpr hr.2) y)
      (matExp_nonneg_of_offdiag M hoff r hr.1 x y)
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun r _ => (hder r).continuousAt.continuousWithinAt
    · exact fun r _ => (hder r).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hder r).deriv]
      exact hpos r (interior_subset hr)
  have h := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simpa [f, zero_smul, matExp_zero, Matrix.one_apply, ite_mul] using h

private lemma pg_solution {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hoff : ∀ x y, x ≠ y → 0 ≤ M x y)
    (F : ℝ → V → ℝ)
    (hd : ∀ r y, HasDerivAt (fun a => F a y)
      (∑ z, M y z * F r z) r)
    (t : ℝ) (ht : 0 ≤ t) (x : V) :
    (∑ y, matExp (t • M) x y * F 0 y) = F t x := by
  have h₁ := pg_subsolution M hoff F
    (fun r y => ∑ z, M y z * F r z) hd
    (fun _ _ _ => le_rfl) t ht x
  have h₂ := pg_subsolution M hoff (fun r y => -F r y)
    (fun r y => -(∑ z, M y z * F r z))
    (fun r y => (hd r y).neg)
    (by
      intro r _ y
      simp only [mul_neg, Finset.sum_neg_distrib, le_refl])
    t ht x
  apply le_antisymm _ h₁
  simpa only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using h₂

private lemma pg_sum_states (m : ℕ) (f : IslandState m → ℝ) :
    (∑ z, f z) = f .omega + ∑ c : IslandCell m, f (.cell c) := by
  let e : (Unit ⊕ IslandCell m) ≃ IslandState m :=
    { toFun := fun x => match x with
        | .inl () => .omega
        | .inr c => .cell c
      invFun := fun z => match z with
        | .omega => .inl ()
        | .cell c => .inr c
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro z; cases z <;> rfl }
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
  simp [e]

private lemma pg_A_pos (m : ℕ) (hm : 2 ≤ m) (i : ℕ) :
    0 < islandA m i := by
  have hp : 0 < m := by omega
  have h (d : ℕ) : 0 < islandARev m d := by
    induction d with
    | zero => simp [islandARev]
    | succ d ih =>
      rw [islandARev]
      positivity
  exact h (m - i)

private lemma pg_cell_pos (m : ℕ) (hm : 2 ≤ m) (c : IslandCell m) :
    0 < islandCellMass m c := by
  have ha := pg_A_pos m hm (c.1.1 + 1)
  have hc : 0 < Nat.choose c.2.1.1 c.2.2.1 :=
    Nat.choose_pos (Nat.le_of_lt_succ c.2.2.2)
  unfold islandCellMass islandTheta
  positivity

private def pg_origin (m : ℕ) (hm : 2 ≤ m) : IslandCell m :=
  ⟨⟨m - 1, by omega⟩, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩⟩

private lemma pg_I_pos (m : ℕ) (hm : 2 ≤ m) : 0 < islandIMass m := by
  unfold islandIMass
  exact lt_of_lt_of_le (pg_cell_pos m hm (pg_origin m hm))
    (Finset.single_le_sum (fun c _ => Nat.zero_le (islandCellMass m c))
      (Finset.mem_univ (pg_origin m hm)))

private lemma pg_mass_pos (m : ℕ) (hm : 2 ≤ m) (z : IslandState m) :
    0 < islandMass m z := by
  cases z with
  | omega =>
    exact Nat.mul_pos (by omega) (pg_I_pos m hm)
  | cell c => exact pg_cell_pos m hm c

private def pg_vol (m : ℕ) (z : IslandState m) : ℝ :=
  islandMass m z

private lemma pg_vol_pos (m : ℕ) (hm : 2 ≤ m) (z : IslandState m) :
    0 < pg_vol m z := by
  unfold pg_vol
  exact_mod_cast pg_mass_pos m hm z

private lemma pg_vol_one (m : ℕ) (hm : 2 ≤ m) (z : IslandState m) :
    1 ≤ pg_vol m z := by
  have h : 1 ≤ islandMass m z := pg_mass_pos m hm z
  unfold pg_vol
  exact_mod_cast h

private lemma pg_total_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < (islandTotalMass m : ℝ) := by
  have h : 0 < islandTotalMass m :=
    Nat.mul_pos (Nat.succ_pos _) (pg_I_pos m hm)
  exact_mod_cast h

private lemma pg_total_ge (m : ℕ) (hm : 2 ≤ m) :
    (m : ℝ) + 1 ≤ (islandTotalMass m : ℝ) := by
  have h : m + 1 ≤ islandTotalMass m := by
    unfold islandTotalMass
    have hi : 1 ≤ islandIMass m := pg_I_pos m hm
    simpa using Nat.mul_le_mul_left (m + 1) hi
  exact_mod_cast h

private lemma pg_star_one (m : ℕ) (hm : 2 ≤ m) :
    1 ≤ (islandTStar m : ℝ) := by
  have hp : 0 < m := by omega
  have h : 0 < islandTStar m := by
    unfold islandTStar
    positivity
  exact_mod_cast (show 1 ≤ islandTStar m from h)

private abbrev PGVertex (m : ℕ) :=
  Σ z : IslandState m, Fin (islandMass m z)

private def pg_pick (m : ℕ) (hm : 2 ≤ m) (z : IslandState m) :
    PGVertex m :=
  ⟨z, ⟨0, pg_mass_pos m hm z⟩⟩

private lemma pg_card (m : ℕ) :
    Fintype.card (PGVertex m) = islandTotalMass m := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hs : (∑ z : IslandState m, (islandMass m z : ℝ)) =
      (islandTotalMass m : ℝ) := by
    rw [pg_sum_states]
    simp only [islandMass, islandTotalMass, islandIMass, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    ring
  exact_mod_cast hs

private def pg_right (b : Bool) : ℝ := if b then 1 else 2

private def pg_repr (f : Bool → ℝ) : Prop :=
  ∃ a d : ℕ, ∀ b, f b = 2 * (a : ℝ) + pg_right b * (d : ℝ)

private lemma pg_repr_zero : pg_repr (fun _ => 0) := by
  exact ⟨0, 0, by intro b; simp⟩

private lemma pg_repr_left (a : ℕ) : pg_repr (fun _ => 2 * (a : ℝ)) := by
  exact ⟨a, 0, by intro b; simp⟩

private lemma pg_repr_right (a : ℕ) :
    pg_repr (fun b => pg_right b * (a : ℝ)) := by
  exact ⟨0, a, by intro b; simp⟩

private lemma pg_repr_add {f g : Bool → ℝ}
    (hf : pg_repr f) (hg : pg_repr g) :
    pg_repr (fun b => f b + g b) := by
  obtain ⟨a, d, ha⟩ := hf
  obtain ⟨a', d', ha'⟩ := hg
  refine ⟨a + a', d + d', ?_⟩
  intro b
  simp only [ha, ha', Nat.cast_add]
  ring

private lemma pg_repr_ite (p : Prop) [Decidable p] {f : Bool → ℝ}
    (hf : pg_repr f) :
    pg_repr (fun b => if p then f b else 0) := by
  by_cases h : p
  · simpa only [if_pos h] using hf
  · simpa only [if_neg h] using pg_repr_zero

private lemma pg_repr_mul (q : ℕ) {f : Bool → ℝ} (hf : pg_repr f) :
    pg_repr (fun b => (q : ℝ) * f b) := by
  obtain ⟨a, d, ha⟩ := hf
  refine ⟨q * a, q * d, ?_⟩
  intro b
  simp only [ha, Nat.cast_mul]
  ring

private lemma pg_repr_nonneg {f : Bool → ℝ} (hf : pg_repr f) (b : Bool) :
    0 ≤ f b := by
  obtain ⟨a, d, ha⟩ := hf
  rw [ha]
  cases b <;> simp [pg_right] <;> positivity

private lemma pg_fwd_repr (m : ℕ) (c : IslandCell m) (z : IslandState m) :
    pg_repr (fun b => islandFwdCond m b c z) := by
  let a := islandA m (c.1.1 + 1) * Nat.choose c.2.1.1 c.2.2.1 * 16 ^ c.2.1.1
  have ha : (a : ℝ) =
      (islandA m (c.1.1 + 1) : ℝ) * (Nat.choose c.2.1.1 c.2.2.1 : ℝ) *
        (16 : ℝ) ^ c.2.1.1 := by
    simp [a]
  by_cases hk : c.2.1.1 < islandK m (c.1.1 + 1)
  · simp only [islandFwdCond, dif_pos hk, ← ha]
    apply pg_repr_add
    · apply pg_repr_ite
      exact pg_repr_left a
    · apply pg_repr_ite
      exact pg_repr_right a
  · simp only [islandFwdCond, dif_neg hk, ← ha]
    apply pg_repr_ite
    refine ⟨2 * a, 0, ?_⟩
    intro b
    push_cast
    ring

private def pg_fwd (m : ℕ) (b : Bool) (x y : IslandState m) : ℝ :=
  match x with
  | .omega => 0
  | .cell c => islandFwdCond m b c y

private lemma pg_directed_repr (m : ℕ) (x y : IslandState m) :
    pg_repr (fun b => pg_fwd m b x y) := by
  cases x with
  | omega => exact pg_repr_zero
  | cell c => exact pg_fwd_repr m c y

private lemma pg_cond_repr (m : ℕ) (x y : IslandState m) :
    pg_repr (fun b => islandCond m b x y) := by
  by_cases h : x = y
  · simp only [islandCond, if_pos h]
    exact pg_repr_zero
  · simp only [islandCond, if_neg h]
    exact pg_repr_add (pg_directed_repr m x y) (pg_directed_repr m y x)

private lemma pg_cond_nonneg (m : ℕ) (b : Bool) (x y : IslandState m) :
    0 ≤ islandCond m b x y :=
  pg_repr_nonneg (pg_cond_repr m x y) b

private lemma pg_cond_symm (m : ℕ) (b : Bool) (x y : IslandState m) :
    islandCond m b x y = islandCond m b y x := by
  by_cases h : x = y
  · subst y
    rfl
  · simp only [islandCond, if_neg h, if_neg (Ne.symm h)]
    exact add_comm _ _

private lemma pg_off (m : ℕ) (hm : 2 ≤ m) (b : Bool) :
    ∀ x y, x ≠ y → 0 ≤ islandGenerator m b x y := by
  intro x y h
  simp only [islandGenerator, Matrix.of_apply, if_neg h]
  exact div_nonneg (pg_cond_nonneg m b x y) (pg_vol_pos m hm x).le

private lemma pg_balance (m : ℕ) (hm : 2 ≤ m) (b : Bool) :
    ∀ x y, pg_vol m x * islandGenerator m b x y =
      pg_vol m y * islandGenerator m b y x := by
  intro x y
  by_cases h : x = y
  · subst y
    rfl
  have hx := (pg_vol_pos m hm x).ne'
  have hy := (pg_vol_pos m hm y).ne'
  simp only [islandGenerator, Matrix.of_apply, if_neg h, if_neg (Ne.symm h)]
  change pg_vol m x * (islandCond m b x y / pg_vol m x) =
    pg_vol m y * (islandCond m b y x / pg_vol m y)
  rw [pg_cond_symm m b y x]
  field_simp

private lemma pg_laplace {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (x : V) (a f : V → ℝ)
    (hz : a x = 0) (hd : M x x = -(∑ y, a y))
    (ho : ∀ y, x ≠ y → M x y = a y) :
    (∑ y, M x y * f y) = ∑ y, a y * (f y - f x) := by
  have h (y : V) : M x y = a y - if y = x then ∑ z, a z else 0 := by
    by_cases hy : y = x
    · subst y
      simp [hz, hd]
    · rw [ho y (Ne.symm hy), if_neg hy, sub_zero]
  simp_rw [h, sub_mul, ite_mul, zero_mul, mul_sub]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_mul]

private lemma pg_island_action (m : ℕ) (b : Bool) (k : ℝ)
    (x : IslandState m) (f : IslandState m → ℝ) :
    (∑ y, (k • islandGenerator m b) x y * f y) =
      ∑ y, k * (islandCond m b x y / pg_vol m x) * (f y - f x) := by
  apply pg_laplace (k • islandGenerator m b) x
    (fun y => k * (islandCond m b x y / pg_vol m x)) f
  · simp [islandCond]
  · simp only [Matrix.smul_apply, smul_eq_mul, islandGenerator, Matrix.of_apply,
      if_true, pg_vol, ← Finset.mul_sum, ← Finset.sum_div, neg_div, mul_neg]
  · intro y hy
    simp [islandGenerator, hy, pg_vol]

private lemma pg_rows (m : ℕ) (b : Bool) :
    ∀ x, ∑ y, islandGenerator m b x y ≤ 0 := by
  intro x
  have h := pg_island_action m b 1 x (fun _ => 1)
  simpa using le_of_eq h

private def pg_factor (m : ℕ) : ℕ :=
  (∏ z : IslandState m, islandMass m z) ^ 2 * (m * islandTStar m)

private def pg_speed (m : ℕ) : ℝ := 2 * (pg_factor m : ℝ)

private lemma pg_prod_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < ∏ z : IslandState m, islandMass m z := by
  exact Finset.prod_pos (fun z _ => pg_mass_pos m hm z)

private lemma pg_factor_ge (m : ℕ) (hm : 2 ≤ m) :
    m * islandTStar m ≤ pg_factor m := by
  have h : 1 ≤ (∏ z : IslandState m, islandMass m z) ^ 2 :=
    Nat.pow_pos (pg_prod_pos m hm)
  unfold pg_factor
  simpa using Nat.mul_le_mul_right (m * islandTStar m) h

private lemma pg_factor_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < pg_factor m := by
  have hp : 0 < m := by omega
  have ht : 0 < islandTStar m := by
    unfold islandTStar
    positivity
  exact lt_of_lt_of_le (Nat.mul_pos hp ht) (pg_factor_ge m hm)

private lemma pg_speed_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < pg_speed m := by
  have h := pg_factor_pos m hm
  unfold pg_speed
  positivity

private lemma pg_factor_dvd (m : ℕ) (x y : IslandState m) :
    islandMass m x * islandMass m y ∣ pg_factor m := by
  have h (z : IslandState m) :
      islandMass m z ∣ ∏ w : IslandState m, islandMass m w :=
    Finset.dvd_prod_of_mem (islandMass m) (Finset.mem_univ z)
  unfold pg_factor
  rw [sq]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (h x) (h y)) _

private def pg_rate (m : ℕ) (b : Bool) (x y : IslandState m) : ℝ :=
  if x = y then 4 * (pg_factor m : ℝ) * (islandTotalMass m : ℝ)
  else pg_speed m * (islandCond m b x y / pg_vol m x) / pg_vol m y

private lemma pg_rate_symm (m : ℕ) (b : Bool) (x y : IslandState m) :
    pg_rate m b x y = pg_rate m b y x := by
  by_cases h : x = y
  · subst y
    rfl
  · simp only [pg_rate, if_neg h, if_neg (Ne.symm h)]
    rw [pg_cond_symm m b y x]
    ring

private lemma pg_rate_nonneg (m : ℕ) (hm : 2 ≤ m) (b : Bool)
    (x y : IslandState m) : 0 ≤ pg_rate m b x y := by
  have hs := pg_speed_pos m hm
  have hx := pg_vol_pos m hm x
  have hy := pg_vol_pos m hm y
  have hc := pg_cond_nonneg m b x y
  unfold pg_rate
  split <;> positivity

private lemma pg_rate_repr (m : ℕ) (hm : 2 ≤ m) (x y : IslandState m) :
    pg_repr (fun b => pg_rate m b x y / 2) := by
  by_cases h : x = y
  · refine ⟨pg_factor m * islandTotalMass m, 0, ?_⟩
    intro b
    simp only [pg_rate, if_pos h, Nat.cast_mul, Nat.cast_zero]
    ring
  · let q := pg_factor m / (islandMass m x * islandMass m y)
    have hq : (q : ℝ) * (pg_vol m x * pg_vol m y) = (pg_factor m : ℝ) := by
      unfold pg_vol
      exact_mod_cast Nat.div_mul_cancel (pg_factor_dvd m x y)
    have hx := (pg_vol_pos m hm x).ne'
    have hy := (pg_vol_pos m hm y).ne'
    have he : (fun b => pg_rate m b x y / 2) =
        (fun b => (q : ℝ) * islandCond m b x y) := by
      funext b
      simp only [pg_rate, if_neg h, pg_speed]
      rw [← hq]
      field_simp
      <;> ring
    rw [he]
    exact pg_repr_mul q (pg_cond_repr m x y)

private abbrev PGEdge {V : Type} (a d : V → V → ℕ) :=
  Σ x : V, Σ y : V, Fin (a x y) ⊕ Fin (d x y)

private def pg_graph {V : Type} [Fintype V] [DecidableEq V]
    (a d : V → V → ℕ) (ha : ∀ x, a x x = 0) (hd : ∀ x, d x x = 0) :
    FiniteMultiGraph V where
  Edge := PGEdge a d
  instFintypeEdge := inferInstance
  src := fun e => e.1
  dst := fun e => e.2.1
  loopless := by
    rintro ⟨x, y, e⟩ h
    change x = y at h
    subst y
    cases e with
    | inl i =>
      exact (Nat.not_lt_zero i.val) (i.isLt.trans_eq (ha x))
    | inr i =>
      exact (Nat.not_lt_zero i.val) (i.isLt.trans_eq (hd x))

private def pg_fee {V : Type} (a d : V → V → ℕ) (b : Bool)
    (e : PGEdge a d) : ℝ :=
  Sum.elim (fun _ => 2) (fun _ => pg_right b) e.2.2

private lemma pg_fee_values {V : Type} (a d : V → V → ℕ) (b : Bool)
    (e : PGEdge a d) : pg_fee a d b e = 1 ∨ pg_fee a d b e = 2 := by
  rcases e with ⟨x, y, e⟩
  cases e <;> cases b <;> simp [pg_fee, pg_right]

private lemma pg_fee_sum {V : Type} [Fintype V] [DecidableEq V]
    (a d : V → V → ℕ) (b : Bool) (x y : V) :
    (∑ e : PGEdge a d, if e.1 = x ∧ e.2.1 = y then pg_fee a d b e else 0) =
      2 * (a x y : ℝ) + pg_right b * (d x y : ℝ) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single x]
  · rw [Fintype.sum_sigma, Finset.sum_eq_single y]
    · simp [pg_fee, Fintype.sum_sum_type, mul_comm]
    · intro z _ hz
      simp [hz]
    · simp
  · intro z _ hz
    simp [hz]
  · simp

private lemma pg_build_graph (m : ℕ) (hm : 2 ≤ m) :
    ∃ (G : FiniteMultiGraph (PGVertex m)) (w : Bool → G.Edge → ℝ),
      (∀ b e, w b e = 1 ∨ w b e = 2) ∧
      ∀ b (x y : PGVertex m), x ≠ y →
        G.conductance (w b) x y = pg_rate m b x.1 y.1 := by
  classical
  have hr (x y : PGVertex m) :
      pg_repr (fun b => if x = y then 0 else pg_rate m b x.1 y.1 / 2) := by
    by_cases h : x = y
    · simp only [if_pos h]
      exact pg_repr_zero
    · simp only [if_neg h]
      exact pg_rate_repr m hm x.1 y.1
  unfold pg_repr at hr
  choose a d h using hr
  have hz (x : PGVertex m) : a x x = 0 ∧ d x x = 0 := by
    have hh := h x x false
    simp only [if_true, pg_right, Bool.false_eq_true, if_false] at hh
    have ha : (a x x : ℝ) = 0 := by
      have : 0 ≤ (d x x : ℝ) := by positivity
      have : 0 ≤ (a x x : ℝ) := by positivity
      linarith
    have hd : (d x x : ℝ) = 0 := by linarith
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hd⟩
  let G := pg_graph a d (fun x => (hz x).1) (fun x => (hz x).2)
  let w : Bool → G.Edge → ℝ := pg_fee a d
  refine ⟨G, w, fun b e => pg_fee_values a d b e, ?_⟩
  intro b x y hxy
  have hs (u v : PGVertex m) (huv : u ≠ v) :
      (∑ e : G.Edge, if G.src e = u ∧ G.dst e = v then w b e else 0) =
        pg_rate m b u.1 v.1 / 2 := by
    have he := h u v b
    simp only [if_neg huv] at he
    exact (pg_fee_sum a d b u v).trans he.symm
  rw [FiniteMultiGraph.conductance, if_neg hxy]
  calc
    _ = (∑ e : G.Edge, if G.src e = x ∧ G.dst e = y then w b e else 0) +
        (∑ e : G.Edge, if G.src e = y ∧ G.dst e = x then w b e else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : G.src e = x
      · have hn : G.src e ≠ y := fun h' => hxy (he.symm.trans h')
        simp [he, hn, hxy]
      · simp [he]
    _ = _ := by
      rw [hs x y hxy, hs y x (Ne.symm hxy), pg_rate_symm m b y.1 x.1]
      ring

private def pg_rank (m : ℕ) : IslandState m → ℕ
  | .omega => 0
  | .cell c => c.1.1 * (islandTStar m + 1) + (islandTStar m - c.2.1.1) + 1

private lemma pg_step (m : ℕ) (hm : 2 ≤ m) (c : IslandCell m) :
    ∃ y : IslandState m, pg_rank m y < pg_rank m (.cell c) ∧
      0 < islandCond m false (.cell c) y := by
  have ha := pg_A_pos m hm (c.1.1 + 1)
  have hc : 0 < Nat.choose c.2.1.1 c.2.2.1 :=
    Nat.choose_pos (Nat.le_of_lt_succ c.2.2.2)
  have hb : 0 < (islandA m (c.1.1 + 1) : ℝ) *
      (Nat.choose c.2.1.1 c.2.2.1 : ℝ) * (16 : ℝ) ^ c.2.1.1 := by
    positivity
  have hh : ∃ y : IslandState m, pg_rank m y < pg_rank m (.cell c) ∧
      0 < islandFwdCond m false c y := by
    by_cases hk : c.2.1.1 < islandK m (c.1.1 + 1)
    · let r : IslandCell m :=
        ⟨c.1, ⟨c.2.1.1 + 1, Nat.succ_lt_succ hk⟩,
          ⟨c.2.2.1, Nat.lt_succ_of_lt c.2.2.2⟩⟩
      refine ⟨.cell r, ?_, ?_⟩
      · have hkt : islandK m (c.1.1 + 1) ≤ islandTStar m := by
          unfold islandK islandTStar
          exact Nat.mul_le_mul_left m
            (Nat.pow_le_pow_right (by decide : 0 < 2) c.1.2)
        simp only [pg_rank, r]
        omega
      · simp only [islandFwdCond, dif_pos hk, r, if_true,
          Bool.false_eq_true, if_false]
        split <;> positivity
    · let y : IslandState m :=
        if isGoodEnd m c.1 c.2.2.1 then .omega
        else if _h : 0 < c.1.1 then
          islandOrigin m ⟨c.1.1 - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.1.2⟩
        else .omega
      refine ⟨y, ?_, ?_⟩
      · dsimp only [y]
        split
        · simp [pg_rank]
        · split
          · rename_i h
            have he : (c.1.1 - 1) * (islandTStar m + 1) +
                (islandTStar m + 1) = c.1.1 * (islandTStar m + 1) := by
              rw [← Nat.succ_mul, show (c.1.1 - 1).succ = c.1.1 by omega]
            simp only [pg_rank, islandOrigin, Nat.sub_zero]
            omega
          · simp [pg_rank]
      · simp only [islandFwdCond, dif_neg hk, y, if_true]
        positivity
  obtain ⟨y, hy, hf⟩ := hh
  have hne : IslandState.cell c ≠ y := by
    intro he
    rw [he] at hy
    exact (lt_irrefl _) hy
  refine ⟨y, hy, ?_⟩
  simp only [islandCond, if_neg hne]
  exact add_pos_of_pos_of_nonneg hf
    (pg_repr_nonneg (pg_directed_repr m y (.cell c)) false)

private lemma pg_connected (m : ℕ) (hm : 2 ≤ m)
    (G : FiniteMultiGraph (PGVertex m)) (w : G.Edge → ℝ)
    (hg : ∀ x y : PGVertex m, x ≠ y →
      G.conductance w x y = pg_rate m false x.1 y.1) :
    G.toSimpleGraph.Connected := by
  classical
  have hadj (x y : PGVertex m) (hne : x ≠ y)
      (hp : 0 < pg_rate m false x.1 y.1) : G.toSimpleGraph.Adj x y := by
    by_contra ha
    have he : G.conductance w x y = 0 := by
      rw [FiniteMultiGraph.conductance, if_neg hne]
      apply Finset.sum_eq_zero
      intro e _
      exact if_neg (fun h => ha ⟨e, h⟩)
    rw [hg x y hne] at he
    exact hp.ne' he
  let root := pg_pick m hm .omega
  have reach : ∀ k : ℕ, ∀ x : PGVertex m, pg_rank m x.1 = k →
      G.toSimpleGraph.Reachable x root := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rintro ⟨z, i⟩ hk
      cases z with
      | omega =>
        by_cases he : (⟨.omega, i⟩ : PGVertex m) = root
        · rw [he]
        · apply SimpleGraph.Adj.reachable
          apply hadj _ _ he
          change 0 < pg_rate m false .omega .omega
          have hp := pg_factor_pos m hm
          have hn := pg_total_pos m hm
          simp only [pg_rate, if_true]
          positivity
      | cell c =>
        obtain ⟨y, hy, hcond⟩ := pg_step m hm c
        have hn : IslandState.cell c ≠ y := by
          intro he
          rw [he] at hy
          exact (lt_irrefl _) hy
        have he : (⟨.cell c, i⟩ : PGVertex m) ≠ pg_pick m hm y :=
          fun h => hn (congrArg Sigma.fst h)
        have had : G.toSimpleGraph.Adj ⟨.cell c, i⟩ (pg_pick m hm y) := by
          apply hadj _ _ he
          change 0 < pg_rate m false (.cell c) y
          have hx := pg_vol_pos m hm (.cell c)
          have hyy := pg_vol_pos m hm y
          have hs := pg_speed_pos m hm
          rw [pg_rate, if_neg hn]
          positivity
        have hlt : pg_rank m y < k := by
          change pg_rank m (.cell c) = k at hk
          exact hy.trans_eq hk
        exact had.reachable.trans (ih _ hlt (pg_pick m hm y) rfl)
  have hr (x : PGVertex m) : G.toSimpleGraph.Reachable x root :=
    reach _ x rfl
  letI : Nonempty (PGVertex m) := ⟨root⟩
  exact ⟨fun x y => (hr x).trans (hr y).symm⟩

private lemma pg_graph_action (m : ℕ) (b : Bool)
    (G : FiniteMultiGraph (PGVertex m)) (w : G.Edge → ℝ)
    (hg : ∀ x y : PGVertex m, x ≠ y →
      G.conductance w x y = pg_rate m b x.1 y.1)
    (x : PGVertex m) (f : PGVertex m → ℝ) :
    (∑ y, graphGenerator G w x y * f y) =
      ∑ z : IslandState m, pg_rate m b x.1 z *
        ((∑ a : Fin (islandMass m z), f ⟨z, a⟩) - pg_vol m z * f x) := by
  have hl := pg_laplace (graphGenerator G w) x (G.conductance w x) f
    (by simp [FiniteMultiGraph.conductance])
    (by simp [graphGenerator])
    (by intro y hy; simp [graphGenerator, hy])
  rw [hl]
  have he (y : PGVertex m) :
      G.conductance w x y * (f y - f x) =
        pg_rate m b x.1 y.1 * (f y - f x) := by
    by_cases h : x = y
    · subst y
      simp
    · rw [hg x y h]
  simp_rw [he]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pg_vol]

private lemma pg_lift_action (m : ℕ) (hm : 2 ≤ m) (b : Bool)
    (G : FiniteMultiGraph (PGVertex m)) (w : G.Edge → ℝ)
    (hg : ∀ x y : PGVertex m, x ≠ y →
      G.conductance w x y = pg_rate m b x.1 y.1)
    (x : PGVertex m) (f : IslandState m → ℝ) :
    (∑ y, graphGenerator G w x y * f y.1) =
      ∑ z, (pg_speed m • islandGenerator m b) x.1 z * f z := by
  rw [pg_graph_action m b G w hg x (fun y => f y.1),
    pg_island_action m b (pg_speed m) x.1 f]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change pg_rate m b x.1 z * (pg_vol m z * f z - pg_vol m z * f x.1) =
    pg_speed m * (islandCond m b x.1 z / pg_vol m x.1) * (f z - f x.1)
  by_cases h : x.1 = z
  · rw [h]
    simp
  · have hz := (pg_vol_pos m hm z).ne'
    rw [pg_rate, if_neg h, ← mul_sub]
    field_simp

private def pg_center (m : ℕ) (u y : PGVertex m) : ℝ :=
  (if y = u then 1 else 0) -
    (1 : Matrix (IslandState m) (IslandState m) ℝ) y.1 u.1 / pg_vol m u.1

private lemma pg_center_sum (m : ℕ) (hm : 2 ≤ m)
    (u : PGVertex m) (z : IslandState m) :
    (∑ a : Fin (islandMass m z), pg_center m u ⟨z, a⟩) = 0 := by
  rcases u with ⟨y, i⟩
  by_cases h : z = y
  · subst z
    have hy := (pg_vol_pos m hm y).ne'
    have he (a : Fin (islandMass m y)) :
        ((⟨y, a⟩ : PGVertex m) = ⟨y, i⟩) ↔ a = i := by simp
    simp only [pg_center, he, Matrix.one_apply, if_true, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    change 1 - pg_vol m y * (1 / pg_vol m y) = 0
    field_simp
    <;> ring
  · have he (a : Fin (islandMass m z)) :
        (⟨z, a⟩ : PGVertex m) ≠ ⟨y, i⟩ :=
      fun h' => h (congrArg Sigma.fst h')
    simp [pg_center, he, Matrix.one_apply, h]

private def pg_exit (m : ℕ) (b : Bool) (x : IslandState m) : ℝ :=
  ∑ z, pg_rate m b x z * pg_vol m z

private lemma pg_center_action (m : ℕ) (hm : 2 ≤ m) (b : Bool)
    (G : FiniteMultiGraph (PGVertex m)) (w : G.Edge → ℝ)
    (hg : ∀ x y : PGVertex m, x ≠ y →
      G.conductance w x y = pg_rate m b x.1 y.1)
    (u x : PGVertex m) :
    (∑ y, graphGenerator G w x y * pg_center m u y) =
      -pg_exit m b u.1 * pg_center m u x := by
  rw [pg_graph_action m b G w hg x (pg_center m u)]
  simp only [pg_center_sum m hm, zero_sub, mul_neg, Finset.sum_neg_distrib]
  by_cases h : x.1 = u.1
  · rw [h]
    simp only [pg_exit, neg_mul, Finset.sum_mul, mul_assoc]
  · have hn : x ≠ u := fun he => h (congrArg Sigma.fst he)
    have hz : pg_center m u x = 0 := by
      simp [pg_center, hn, Matrix.one_apply, h]
    simp [hz]

private lemma pg_exit_ge (m : ℕ) (hm : 2 ≤ m) (b : Bool) (x : IslandState m) :
    pg_speed m * (islandTotalMass m : ℝ) ≤ pg_exit m b x := by
  have h := Finset.single_le_sum
    (s := Finset.univ)
    (f := fun z => pg_rate m b x z * pg_vol m z)
    (fun z _ => mul_nonneg (pg_rate_nonneg m hm b x z) (pg_vol_pos m hm z).le)
    (Finset.mem_univ x)
  apply le_trans _ h
  rw [pg_rate, if_pos rfl, pg_speed]
  have hx := pg_vol_one m hm x
  have hnn : 0 ≤ (pg_factor m : ℝ) * (islandTotalMass m : ℝ) := by positivity
  nlinarith [mul_nonneg hnn (sub_nonneg.mpr hx)]

private lemma pg_diagonal (m : ℕ) (hm : 2 ≤ m) (b : Bool)
    (G : FiniteMultiGraph (PGVertex m)) (w : G.Edge → ℝ)
    (hg : ∀ x y : PGVertex m, x ≠ y →
      G.conductance w x y = pg_rate m b x.1 y.1)
    (t : ℝ) (ht : 0 ≤ t) (u : PGVertex m) :
    graphHeatKernel G w t u u =
      islandKernel m b (pg_speed m * t) u.1 u.1 +
        (1 - 1 / pg_vol m u.1) * Real.exp (-pg_exit m b u.1 * t) := by
  let M := graphGenerator G w
  let A := pg_speed m • islandGenerator m b
  have hoff : ∀ x y, x ≠ y → 0 ≤ M x y := by
    intro x y h
    simp only [M, graphGenerator, Matrix.of_apply, if_neg h, hg x y h]
    exact pg_rate_nonneg m hm b x.1 y.1
  have hlift := pg_solution M hoff
    (fun r x => matExp (r • A) x.1 u.1)
    (by
      intro r x
      change HasDerivAt (fun a => matExp (a • A) x.1 u.1)
        (∑ y, graphGenerator G w x y * matExp (r • A) y.1 u.1) r
      rw [pg_lift_action m hm b G w hg x (fun z => matExp (r • A) z u.1)]
      exact (hasDerivAt_matExp_smul A r x.1 u.1).1)
    t ht u
  let rate := pg_exit m b u.1
  have hcenter := pg_solution M hoff
    (fun r x => Real.exp (-rate * r) * pg_center m u x)
    (by
      intro r x
      have hact :
          (∑ y, M x y * (Real.exp (-rate * r) * pg_center m u y)) =
            Real.exp (-rate * r) * (-rate * pg_center m u x) := by
        calc
          _ = Real.exp (-rate * r) * (∑ y, M x y * pg_center m u y) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y _
            ring
          _ = _ := congrArg (fun a : ℝ => Real.exp (-rate * r) * a)
            (pg_center_action m hm b G w hg u x)
      change HasDerivAt (fun a => Real.exp (-rate * a) * pg_center m u x)
        (∑ y, M x y * (Real.exp (-rate * r) * pg_center m u y)) r
      rw [hact]
      convert (((hasDerivAt_id' r).const_mul (-rate)).exp.mul_const
        (pg_center m u x)) using 1 <;> ring)
    t ht u
  simp only [zero_smul, matExp_zero] at hlift
  simp only [mul_zero, Real.exp_zero, one_mul] at hcenter
  have he :
      (∑ y, matExp (t • M) u y * pg_center m u y) =
        matExp (t • M) u u -
          (∑ y, matExp (t • M) u y *
            (1 : Matrix (IslandState m) (IslandState m) ℝ) y.1 u.1) / pg_vol m u.1 := by
    simp only [pg_center, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← mul_div_assoc, ← Finset.sum_div]
  rw [he, hlift] at hcenter
  have hc : pg_center m u u = 1 - 1 / pg_vol m u.1 := by
    simp [pg_center, Matrix.one_apply]
  rw [hc] at hcenter
  have hsm : t • A = (pg_speed m * t) • islandGenerator m b := by
    unfold A
    rw [smul_smul, mul_comm]
  rw [hsm] at hcenter
  change matExp (t • M) u u =
    matExp ((pg_speed m * t) • islandGenerator m b) u.1 u.1 / pg_vol m u.1 +
      (1 - 1 / pg_vol m u.1) * Real.exp (-rate * t)
  linarith only [hcenter]

private def pg_extend (m : ℕ) (f : IslandCell m → ℝ) : IslandState m → ℝ
  | .omega => 0
  | .cell c => f c

private lemma pg_killed_le (m : ℕ) (hm : 2 ≤ m) (t : ℝ) (ht : 0 ≤ t)
    (x y : IslandCell m) :
    matExp (t • islandKilledGenerator m true) x y ≤
      matExp (t • islandGenerator m true) (.cell x) (.cell y) := by
  let M := islandGenerator m true
  let K := islandKilledGenerator m true
  let F : ℝ → IslandState m → ℝ := fun r =>
    pg_extend m (fun c => matExp (r • K) c y)
  let D : ℝ → IslandState m → ℝ := fun r =>
    pg_extend m (fun c => (K * matExp (r • K)) c y)
  have hoff := pg_off m hm true
  have hkoff : ∀ c d, c ≠ d → 0 ≤ K c d := by
    intro c d h
    exact hoff (.cell c) (.cell d) (by simpa)
  have hd : ∀ r z, HasDerivAt (fun a => F a z) (D r z) r := by
    intro r z
    cases z with
    | omega => exact hasDerivAt_const r 0
    | cell c => exact (hasDerivAt_matExp_smul K r c y).1
  have hle : ∀ r, 0 ≤ r → ∀ z, D r z ≤ ∑ w, M z w * F r w := by
    intro r hr z
    rw [pg_sum_states]
    cases z with
    | omega =>
      simp only [D, F, pg_extend, mul_zero, zero_add]
      apply Finset.sum_nonneg
      intro c _
      exact mul_nonneg (hoff .omega (.cell c) (by simp))
        (matExp_nonneg_of_offdiag K hkoff r hr c y)
    | cell c =>
      simp only [D, F, pg_extend, mul_zero, zero_add, Matrix.mul_apply]
      exact le_rfl
  have h := pg_subsolution M hoff F D hd hle t ht (.cell x)
  rw [pg_sum_states] at h
  simpa [F, pg_extend, zero_smul, matExp_zero, Matrix.one_apply, mul_ite, M, K] using h

private def pg_tau (m : ℕ) : ℝ :=
  ((m : ℝ) - 1) * (islandTStar m : ℝ) / 10

private lemma pg_tau_pos (m : ℕ) (hm : 2 ≤ m) : 0 < pg_tau m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < (islandTStar m : ℝ) :=
    lt_of_lt_of_le zero_lt_one (pg_star_one m hm)
  have hp : 0 < (m : ℝ) - 1 := by linarith
  unfold pg_tau
  positivity

private lemma pg_scalar_sq (I v a : ℝ) (hI : 0 < I) (hv : 0 < v) :
    a ≤ I * (v * (a / v) ^ 2) + v / (4 * I) := by
  field_simp
  nlinarith [sq_nonneg (2 * I * a - v)]

private lemma pg_balance_sq (v w a b : ℝ) (hv : 0 < v) (hw : 0 < w)
    (h : v * a = w * b) :
    a * b / v = w * (a / w) ^ 2 := by
  have he : b = v * a / w := by
    apply (eq_div_iff hw.ne').2
    exact (mul_comm b w).trans h.symm
  rw [he]
  field_simp
  <;> ring

private lemma pg_slow_lower (m : ℕ) (hm : 2 ≤ m)
    (hs : 1 / 2 ≤ islandSurvProb m (by omega) true (pg_tau m)) :
    ((m : ℝ) + 1) / 4 ≤ (islandTotalMass m : ℝ) *
      islandKernel m true (2 * pg_tau m)
        (.cell (pg_origin m hm)) (.cell (pg_origin m hm)) := by
  let x := pg_origin m hm
  let M := islandGenerator m true
  let t := pg_tau m
  let I : ℝ := islandIMass m
  let a : IslandCell m → ℝ := fun c => matExp (t • M) (.cell x) (.cell c)
  let q : IslandState m → ℝ := fun z =>
    pg_vol m z * (matExp (t • M) (.cell x) z / pg_vol m z) ^ 2
  have hI : 0 < I := by
    unfold I
    exact_mod_cast pg_I_pos m hm
  have ht : 0 ≤ t := (pg_tau_pos m hm).le
  have hsurv : 1 / 2 ≤ ∑ c, a c := by
    apply le_trans hs
    unfold islandSurvProb
    apply Finset.sum_le_sum
    intro c _
    exact pg_killed_le m hm t ht x c
  have hv : (∑ c : IslandCell m, pg_vol m (.cell c)) = I := by
    simp [I, pg_vol, islandMass, islandIMass]
  have hsums : (∑ c, a c) ≤ I * (∑ c : IslandCell m, q (.cell c)) + 1 / 4 := by
    calc
      _ ≤ ∑ c : IslandCell m, (I * q (.cell c) + pg_vol m (.cell c) / (4 * I)) := by
        apply Finset.sum_le_sum
        intro c _
        exact pg_scalar_sq I (pg_vol m (.cell c)) (a c) hI
          (pg_vol_pos m hm (.cell c))
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hv]
        field_simp
        <;> ring
  have hq : 1 / 4 ≤ I * (∑ z, q z) := by
    rw [pg_sum_states]
    have hw : 0 ≤ q .omega :=
      mul_nonneg (pg_vol_pos m hm .omega).le (sq_nonneg _)
    nlinarith [mul_nonneg hI.le hw]
  have hdiag :
      matExp ((2 * t) • M) (.cell x) (.cell x) / pg_vol m (.cell x) =
        ∑ z, q z := by
    rw [two_mul, matExp_smul_add, Matrix.mul_apply, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    exact pg_balance_sq (pg_vol m (.cell x)) (pg_vol m z)
      (matExp (t • M) (.cell x) z) (matExp (t • M) z (.cell x))
      (pg_vol_pos m hm (.cell x)) (pg_vol_pos m hm z)
      (matExp_reversible M (pg_vol m) (pg_balance m hm true) t (.cell x) z)
  have hn : (islandTotalMass m : ℝ) = ((m : ℝ) + 1) * I := by
    simp [islandTotalMass, I]
  change ((m : ℝ) + 1) / 4 ≤ (islandTotalMass m : ℝ) *
    (matExp ((2 * t) • M) (.cell x) (.cell x) / pg_vol m (.cell x))
  rw [hdiag, hn, mul_assoc]
  have hp : 0 ≤ (m : ℝ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hq hp]

private def pg_time (m : ℕ) : ℝ := 2 * pg_tau m / pg_speed m

private lemma pg_time_pos (m : ℕ) (hm : 2 ≤ m) : 0 < pg_time m := by
  have ht := pg_tau_pos m hm
  have hp := pg_speed_pos m hm
  unfold pg_time
  positivity

private lemma pg_time_eq (m : ℕ) (hm : 2 ≤ m) :
    pg_speed m * pg_time m = 2 * pg_tau m := by
  have hp := (pg_speed_pos m hm).ne'
  unfold pg_time
  field_simp

private lemma pg_time_le (m : ℕ) (hm : 2 ≤ m) : pg_time m ≤ 1 := by
  have hf : (m : ℝ) * (islandTStar m : ℝ) ≤ (pg_factor m : ℝ) := by
    exact_mod_cast pg_factor_ge m hm
  have ht : 0 ≤ (islandTStar m : ℝ) := by positivity
  have hp : 0 ≤ (m : ℝ) * (islandTStar m : ℝ) := by positivity
  unfold pg_time
  apply (div_le_iff₀ (pg_speed_pos m hm)).2
  unfold pg_tau pg_speed
  nlinarith

private lemma pg_fast_threshold (m : ℕ) (hm : 2 ≤ m) (C : ℝ)
    (i : ℕ) (hi : 1 ≤ i)
    (hlarge : 5 * (C + 1) * (i : ℝ) + 1 ≤ (m : ℝ))
    (t : ℝ) (ht : pg_time m / (i : ℝ) ≤ t) :
    (C + 1) * (islandTStar m : ℝ) ≤ pg_speed m * t := by
  have hi' : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have h₁ := (div_le_iff₀ hi').1 ht
  have h₂ := mul_le_mul_of_nonneg_left h₁ (pg_speed_pos m hm).le
  rw [pg_time_eq m hm] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hlarge
    (show 0 ≤ (islandTStar m : ℝ) by positivity)
  apply (mul_le_mul_iff_left₀ hi').mp
  unfold pg_tau at h₂
  nlinarith

private lemma pg_exp_bound (m : ℕ) (hm : 2 ≤ m) (b : Bool)
    (z : IslandState m) (t : ℝ) (ht : 0 ≤ t) (hs : 1 ≤ pg_speed m * t) :
    Real.exp (-pg_exit m b z * t) ≤ 1 / (islandTotalMass m : ℝ) := by
  have hn := pg_total_pos m hm
  have h₁ := mul_le_mul_of_nonneg_right (pg_exit_ge m hm b z) ht
  have h₂ := mul_le_mul_of_nonneg_left hs hn.le
  have h₃ : (islandTotalMass m : ℝ) ≤ pg_exit m b z * t := by
    nlinarith
  have he : (islandTotalMass m : ℝ) ≤ Real.exp (pg_exit m b z * t) := by
    linarith [Real.add_one_le_exp (pg_exit m b z * t)]
  rw [neg_mul, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hn he

private lemma pg_correction_nonneg (m : ℕ) (hm : 2 ≤ m) (b : Bool)
    (z : IslandState m) (t : ℝ) :
    0 ≤ (1 - 1 / pg_vol m z) * Real.exp (-pg_exit m b z * t) := by
  have hv := pg_vol_pos m hm z
  have h : 1 / pg_vol m z ≤ 1 := by
    rw [div_le_iff₀ hv, one_mul]
    exact pg_vol_one m hm z
  exact mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos _).le

private lemma pg_fast_upper (m : ℕ) (hm : 2 ≤ m) (C : ℝ) (hC : 0 < C)
    (hfast : ∀ z : IslandState m, ∀ t : ℝ,
      C * (islandTStar m : ℝ) ≤ t →
        islandKernel m false t z z ≤ C / (islandTotalMass m : ℝ))
    (G : FiniteMultiGraph (PGVertex m)) (w : G.Edge → ℝ)
    (hg : ∀ x y : PGVertex m, x ≠ y →
      G.conductance w x y = pg_rate m false x.1 y.1)
    (i : ℕ) (hi : 1 ≤ i)
    (hlarge : 5 * (C + 1) * (i : ℝ) + 1 ≤ (m : ℝ))
    (u : PGVertex m) (t : ℝ) (ht : pg_time m / (i : ℝ) ≤ t) :
    graphHeatKernel G w t u u ≤ (C + 1) / (Fintype.card (PGVertex m) : ℝ) := by
  have hi' : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have ht' : 0 ≤ t :=
    le_trans (div_nonneg (pg_time_pos m hm).le hi'.le) ht
  have hth := pg_fast_threshold m hm C i hi hlarge t ht
  have hstar := pg_star_one m hm
  have h₁ : C * (islandTStar m : ℝ) ≤ pg_speed m * t := by
    linarith
  have h₂ : 1 ≤ pg_speed m * t := by
    nlinarith [mul_nonneg hC.le (show 0 ≤ (islandTStar m : ℝ) by positivity)]
  have h₃ := hfast u.1 _ h₁
  have h₄ := pg_exp_bound m hm false u.1 t ht' h₂
  have hv : 0 ≤ 1 / pg_vol m u.1 :=
    div_nonneg zero_le_one (pg_vol_pos m hm u.1).le
  have h₅ :
      (1 - 1 / pg_vol m u.1) * Real.exp (-pg_exit m false u.1 * t) ≤
        1 / (islandTotalMass m : ℝ) := by
    apply le_trans _ h₄
    exact mul_le_of_le_one_left (Real.exp_pos _).le (sub_le_self _ hv)
  rw [pg_diagonal m hm false G w hg t ht' u, pg_card, add_div]
  exact add_le_add h₃ h₅

private lemma pg_slow_graph (m : ℕ) (hm : 2 ≤ m)
    (hs : 1 / 2 ≤ islandSurvProb m (by omega) true (pg_tau m))
    (G : FiniteMultiGraph (PGVertex m)) (w : G.Edge → ℝ)
    (hg : ∀ x y : PGVertex m, x ≠ y →
      G.conductance w x y = pg_rate m true x.1 y.1)
    [Nonempty (PGVertex m)] :
    ((m : ℝ) + 1) / 4 ≤ (Fintype.card (PGVertex m) : ℝ) *
      Finset.univ.sup' Finset.univ_nonempty
        (fun u => graphHeatKernel G w (pg_time m) u u) := by
  let u := pg_pick m hm (.cell (pg_origin m hm))
  have hd := pg_diagonal m hm true G w hg (pg_time m)
    (pg_time_pos m hm).le u
  rw [pg_time_eq m hm] at hd
  have hl :
      islandKernel m true (2 * pg_tau m) u.1 u.1 ≤
        graphHeatKernel G w (pg_time m) u u := by
    rw [hd]
    exact le_add_of_nonneg_right (pg_correction_nonneg m hm true u.1 (pg_time m))
  have hu : graphHeatKernel G w (pg_time m) u u ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun v => graphHeatKernel G w (pg_time m) v v) :=
    Finset.le_sup' (fun v => graphHeatKernel G w (pg_time m) v v)
      (Finset.mem_univ u)
  rw [pg_card]
  exact le_trans (pg_slow_lower m hm hs)
    (mul_le_mul_of_nonneg_left (hl.trans hu) (pg_total_pos m hm).le)

private lemma pg_large (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a ≤ ((n + 2 : ℕ) : ℝ) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_atTop.1 h a] with n hn
  push_cast
  linarith

private lemma pg_eventual_survival :
    ∀ᶠ n : ℕ in atTop,
      1 / 2 ≤ islandSurvProb (n + 2) (by omega) true (pg_tau (n + 2)) := by
  have h := lem_slow.eventually (Ioi_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop k] with n hn
  have h' := hk (n + 2) (by omega)
  have hm : 2 ≤ n + 2 := by omega
  simp only [Set.mem_Ioi, dif_pos hm] at h'
  exact le_of_lt h'

private lemma pg_card_tendsto :
    Tendsto (fun n : ℕ => (Fintype.card (PGVertex (n + 2)) : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [pg_large a] with n hn
  rw [pg_card]
  have h := pg_total_ge (n + 2) (by omega)
  linarith

private lemma pg_ratio_tendsto :
    Tendsto (fun n : ℕ =>
      pg_time (n + 2) / (Fintype.card (PGVertex (n + 2)) : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp pg_card_tendsto
  apply squeeze_zero
  · intro n
    exact div_nonneg (pg_time_pos (n + 2) (by omega)).le (by positivity)
  · intro n
    change pg_time (n + 2) / (Fintype.card (PGVertex (n + 2)) : ℝ) ≤
      (Fintype.card (PGVertex (n + 2)) : ℝ)⁻¹
    rw [← one_div]
    exact div_le_div_of_nonneg_right (pg_time_le (n + 2) (by omega)) (by positivity)
  · exact h

/-- **Proposition 4.1 (`prop:graphs`):** There exist a constant `C₀ > 0`, finite connected
multigraphs `Γ_n` on nonempty finite vertex types `V_n` with `N_n = card(V_n) → ∞`, two edge
weights `w^(1), w^(2)` with values in `{1, 2}`, and numbers `s_n > 0` such that:
(a) for every `i ≥ 1` and all sufficiently large `n`, `q_s^(1)(u, u) ≤ C₀ / N_n` for all `u` and
    all `s ≥ s_n / i`;
(b) `N_n * max_u q_{s_n}^(2)(u, u) → ∞` as `n → ∞`;
(c) `s_n / N_n → 0` as `n → ∞`. -/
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
      Filter.Tendsto (fun n => s n / (Fintype.card (V n) : ℝ)) Filter.atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC, hfast⟩ := lem_fast
  have hex (n : ℕ) := pg_build_graph (n + 2) (by omega)
  choose G w hw using hex
  letI hne : ∀ n : ℕ, Nonempty (PGVertex (n + 2)) :=
    fun n => ⟨pg_pick (n + 2) (by omega) .omega⟩
  refine ⟨C + 1, fun n => PGVertex (n + 2),
    fun n => inferInstance, fun n => inferInstance, hne,
    G, fun n => w n false, fun n => w n true, fun n => pg_time (n + 2),
    by positivity, ?_, pg_card_tendsto, ?_, ?_, ?_, ?_, ?_, pg_ratio_tendsto⟩
  · intro n
    exact pg_connected (n + 2) (by omega) (G n) (w n false) ((hw n).2 false)
  · intro n e
    exact (hw n).1 false e
  · intro n e
    exact (hw n).1 true e
  · intro n
    exact pg_time_pos (n + 2) (by omega)
  · intro i hi
    filter_upwards [pg_large (5 * (C + 1) * (i : ℝ) + 1)] with n hn
    intro u t ht
    exact pg_fast_upper (n + 2) (by omega) C hC (hfast (n + 2) (by omega))
      (G n) (w n false) ((hw n).2 false) i hi hn u t ht
  · apply tendsto_atTop.2
    intro a
    filter_upwards [pg_large (4 * a), pg_eventual_survival] with n hn hs
    apply le_trans _ (pg_slow_graph (n + 2) (by omega) hs
      (G n) (w n true) ((hw n).2 true))
    linarith

end

end HeatKernelQI

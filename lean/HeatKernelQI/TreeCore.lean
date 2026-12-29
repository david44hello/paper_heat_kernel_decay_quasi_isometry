-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatKernelQI.Defs
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Aesop

@[expose] public section

open scoped BigOperators Topology

namespace HeatKernelQI

noncomputable section

private def scales : ℕ → ℕ
  | 0 => 3
  | i + 1 => scales i ^ 4

private lemma scales_ge (i : ℕ) : 3 ≤ scales i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [scales]
    exact le_trans (by norm_num : 3 ≤ 3 ^ 4) (Nat.pow_le_pow_left ih 4)

private lemma scales_strict : StrictMono scales := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [scales]
  have h := scales_ge i
  have h₁ : 1 < scales i := by omega
  simpa using pow_lt_pow_right₀ h₁ (by decide : 1 < 4)

private lemma scales_top : Filter.Tendsto scales Filter.atTop Filter.atTop :=
  scales_strict.tendsto_atTop

private def armLength (n : ℕ) : ℕ := by
  classical
  exact if ∃ i, scales i = n then n ^ 2 else 0

private lemma armLength_at (i : ℕ) : armLength (scales i) = scales i ^ 2 := by
  classical
  simp [armLength, show ∃ j, scales j = scales i from ⟨i, rfl⟩]

private lemma armLength_le (n : ℕ) : armLength n ≤ n ^ 2 := by
  classical
  unfold armLength
  split <;> omega

private lemma armLength_earlier (i n : ℕ) (hn : n < scales i) :
    armLength n ^ 2 ≤ scales i := by
  classical
  unfold armLength
  split
  · next h =>
      obtain ⟨j, rfl⟩ := h
      have hj : j < i := scales_strict.lt_iff_lt.mp hn
      calc
        (scales j ^ 2) ^ 2 = scales (j + 1) := by
          rw [scales, ← pow_mul]
        _ ≤ scales i := scales_strict.monotone hj
  · simp

private inductive TV where
  | line (n : ℕ)
  | branch (n : ℕ) (w : List Bool)
  | arm (n j : ℕ) (hj : j < armLength n)
  deriving DecidableEq

private def vertexCode : TV → ℕ × (ℕ ⊕ List Bool)
  | .line n => (n, .inl 0)
  | .branch n w => (n, .inr w)
  | .arm n j _ => (n, .inl (j + 1))

private theorem vertexCode_injective : Function.Injective vertexCode := by
  intro x y h
  cases x <;> cases y <;> simp [vertexCode] at h ⊢ <;> aesop

private instance tvCountable : Countable TV :=
  vertexCode_injective.countable

private def depth : TV → ℕ
  | .line n => n
  | .branch n w => n + w.length + 1
  | .arm n j _ => n + j + 1

private def parent : TV → TV
  | .line n => .line (n - 1)
  | .branch n [] => .line n
  | .branch n (_ :: w) => .branch n w
  | .arm n 0 _ => .line n
  | .arm n (j + 1) h => .arm n j (by omega)

private lemma depth_parent (v : TV) (hv : v ≠ .line 0) :
    depth (parent v) + 1 = depth v := by
  cases v with
  | line n =>
    cases n with
    | zero => contradiction
    | succ n => simp [depth, parent]
  | branch n w =>
    cases w <;> simp [parent, depth] <;> omega
  | arm n j h =>
    cases j <;> simp [parent, depth] <;> omega

private def nextArm (n j : ℕ) : Finset TV :=
  if h : j < armLength n then {.arm n j h} else ∅

private def children : TV → Finset TV
  | .line n => insert (.line (n + 1)) (insert (.branch n []) (nextArm n 0))
  | .branch n w => {.branch n (false :: w), .branch n (true :: w)}
  | .arm n j _ => nextArm n (j + 1)

private lemma mem_nextArm (x : TV) (n j : ℕ) :
    x ∈ nextArm n j ↔ ∃ h : j < armLength n, x = .arm n j h := by
  unfold nextArm
  split
  · next h =>
      simp [h]
  · next h =>
      simp [h]

private lemma mem_children (x y : TV) :
    y ∈ children x ↔ y ≠ .line 0 ∧ parent y = x := by
  cases y with
  | line n =>
    cases n with
    | zero =>
      cases x <;> simp [children, mem_nextArm, parent]
    | succ n =>
      cases x <;> simp [children, mem_nextArm, parent, eq_comm]
  | branch n w =>
    cases w with
    | nil =>
      cases x <;> simp [children, mem_nextArm, parent, eq_comm]
    | cons b w =>
      cases b <;> cases x <;>
        simp [children, mem_nextArm, parent, eq_comm, and_comm]
  | arm n j hj =>
    cases j with
    | zero =>
      cases x <;> simp [children, mem_nextArm, parent, hj, eq_comm] <;> aesop
    | succ j =>
      cases x <;> simp [children, mem_nextArm, parent, hj, eq_comm] <;> aesop

private lemma depth_child {x y : TV} (h : y ∈ children x) :
    depth x + 1 = depth y := by
  obtain ⟨hy, rfl⟩ := (mem_children x y).mp h
  exact depth_parent y hy

private def TG : SimpleGraph TV where
  Adj x y := y ∈ children x ∨ x ∈ children y
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => by
    have hx : x ∈ children x := h.elim id id
    have := depth_child hx
    omega⟩

private lemma adj_iff (x y : TV) :
    TG.Adj x y ↔
      (y ≠ .line 0 ∧ parent y = x) ∨ (x ≠ .line 0 ∧ parent x = y) := by
  change (y ∈ children x ∨ x ∈ children y) ↔ _
  rw [mem_children, mem_children]

private lemma adj_parent (x : TV) (hx : x ≠ .line 0) :
    TG.Adj x (parent x) :=
  (adj_iff _ _).mpr (Or.inr ⟨hx, rfl⟩)

private def neighbors (x : TV) : Finset TV :=
  if x = .line 0 then children x else insert (parent x) (children x)

private lemma mem_neighbors (x y : TV) :
    y ∈ neighbors x ↔ TG.Adj x y := by
  rw [adj_iff]
  unfold neighbors
  split
  · next h =>
      simp [h, mem_children]
  · next h =>
      simp [h, mem_children, eq_comm, or_comm]

private instance tvNeighbors (x : TV) : Fintype (TG.neighborSet x) :=
  Fintype.ofFinset (neighbors x) (fun y => mem_neighbors x y)

private lemma neighborFinset_eq (x : TV) :
    TG.neighborFinset x = neighbors x := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, mem_neighbors]

private lemma nextArm_card (n j : ℕ) : (nextArm n j).card ≤ 1 := by
  unfold nextArm
  split <;> simp

private lemma children_card (x : TV) : (children x).card ≤ 3 := by
  cases x with
  | line n =>
    simp only [children]
    have h₁ := Finset.card_insert_le (.branch n [] : TV) (nextArm n 0)
    have h₂ := Finset.card_insert_le (.line (n + 1) : TV)
      (insert (.branch n []) (nextArm n 0))
    have h₃ := nextArm_card n 0
    omega
  | branch n w =>
    simp [children]
  | arm n j h =>
    exact le_trans (nextArm_card n (j + 1)) (by decide)

private lemma treeDegree (x : TV) : (TG.neighborFinset x).card ≤ 5 := by
  rw [neighborFinset_eq]
  have hc := children_card x
  have hi := Finset.card_insert_le (parent x) (children x)
  unfold neighbors
  split <;> omega

private lemma treeReachable (x : TV) : TG.Reachable x (.line 0) := by
  by_cases hx : x = .line 0
  · subst x
    exact SimpleGraph.Reachable.refl _
  · exact (adj_parent x hx).reachable.trans (treeReachable (parent x))
termination_by depth x
decreasing_by
  have := depth_parent x hx
  omega

private lemma treeConnected : TG.Connected := by
  letI : Nonempty TV := ⟨.line 0⟩
  have h : TG.Preconnected := fun x y =>
    (treeReachable x).trans (treeReachable y).symm
  first
  | exact ⟨h, inferInstance⟩
  | exact ⟨h⟩
  | exact ⟨inferInstance, h⟩
  | exact ⟨.line 0, fun x => (treeReachable x).symm⟩

private lemma adj_depth {x y : TV} (h : TG.Adj x y) :
    (depth x + 1 = depth y ∧ parent y = x) ∨
    (depth y + 1 = depth x ∧ parent x = y) := by
  rcases (adj_iff _ _).mp h with ⟨hy, e⟩ | ⟨hx, e⟩
  · exact Or.inl ⟨by rw [← e]; exact depth_parent y hy, e⟩
  · exact Or.inr ⟨by rw [← e]; exact depth_parent x hx, e⟩

private def below (z x : TV) : Prop :=
  depth z ≤ depth x ∧ (parent^[depth x - depth z]) x = z

private lemma below_step {z x y : TV} (hd : depth x + 1 = depth y)
    (hp : parent y = x) (hy : y ≠ z) :
    below z x ↔ below z y := by
  unfold below
  by_cases h : depth z ≤ depth x
  · rw [show depth y - depth z = depth x - depth z + 1 by omega,
      Function.iterate_succ_apply, hp]
    simp [h, show depth z ≤ depth y by omega]
  · have he : depth y - depth z = 0 := by omega
    simp [h, he, hy]

private lemma below_walk {x y : TV} (p : TG.Walk x y) (z : TV)
    (h : s(z, parent z) ∉ p.edges) :
    below z x ↔ below z y := by
  induction p with
  | nil => exact Iff.rfl
  | @cons a b c hab p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at h
    refine Iff.trans ?_ (ih h.2)
    rcases adj_depth hab with ⟨hd, hp⟩ | ⟨hd, hp⟩
    · apply below_step hd hp
      intro e
      subst b
      apply h.1
      rw [hp, Sym2.eq_swap]
    · symm
      apply below_step hd hp
      intro e
      subst a
      apply h.1
      rw [hp]

private lemma parent_bridge (z : TV) (hz : z ≠ .line 0) :
    TG.IsBridge s(z, parent z) := by
  rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
  intro p
  by_contra h
  have hz' : below z z := by simp [below]
  have hp := ((below_walk p z h).mp hz').1
  have hd := depth_parent z hz
  omega

private lemma treeAcyclic : TG.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_isBridge]
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    change TG.Adj x y at he
    rcases (adj_iff x y).mp he with ⟨hy, hp⟩ | ⟨hx, hp⟩
    · subst x
      rw [Sym2.eq_swap]
      exact parent_bridge y hy
    · subst y
      exact parent_bridge x hx

private lemma treeIsTree : TG.IsTree :=
  ⟨treeConnected, treeAcyclic⟩

private def isBranch : TV → Prop
  | .branch _ _ => True
  | _ => False

private def treeWeight (W : ℝ) (x y : TV) : ℝ := by
  classical
  exact if TG.Adj x y then
    if isBranch x ∨ isBranch y then W else 1
  else 0

private lemma treeWeight_symm (W : ℝ) (x y : TV) :
    treeWeight W x y = treeWeight W y x := by
  classical
  unfold treeWeight
  by_cases h : TG.Adj x y
  · simp only [if_pos h, if_pos h.symm, or_comm]
  · have h' : ¬ TG.Adj y x := fun e => h e.symm
    rw [if_neg h, if_neg h']

private lemma treeWeight_on (ε W : ℝ) (hW : W = 1 ∨ W = 1 + ε) :
    IsEdgeWeightOn TG (treeWeight W) 1 (1 + ε) := by
  classical
  refine ⟨treeWeight_symm W, ?_, ?_⟩
  · intro x y h
    unfold treeWeight
    rw [if_pos h]
    split
    · exact hW
    · exact Or.inl rfl
  · intro x y h
    unfold treeWeight
    rw [if_neg h]

private lemma treeWeight_bound (ε W : ℝ) (hε : 0 < ε)
    (hW : W = 1 ∨ W = 1 + ε) (x y : TV) :
    |treeWeight W x y| ≤ 1 + ε := by
  have hw := treeWeight_on ε W hW
  by_cases h : TG.Adj x y
  · rcases hw.2.1 x y h with e | e
    · rw [e, abs_one]
      linarith
    · rw [e, abs_of_pos (by linarith : 0 < 1 + ε)]
  · rw [hw.2.2 x y h, abs_zero]
    linarith

private lemma treeWeight_nonneg (W : ℝ) (hW : 0 ≤ W) (x y : TV) :
    0 ≤ treeWeight W x y := by
  classical
  unfold treeWeight
  split
  · split <;> linarith
  · exact le_rfl

private def lap (W : ℝ) (f : TV → ℝ) (x : TV) : ℝ :=
  ∑ y ∈ TG.neighborFinset x, treeWeight W x y * (f y - f x)

private def profile (r : ℝ) (x : ℕ → ℝ) (F : ℕ → ℕ → ℝ) : TV → ℝ
  | .line n => x n
  | .branch n w => x n * r ^ (w.length + 1)
  | .arm n j _ => F n (j + 1)

private def horizontal (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  x (n - 1) + x (n + 1) - 2 * x n

private def edgeTerm (W : ℝ) (f : TV → ℝ) (x y : TV) : ℝ := by
  classical
  exact (if isBranch x ∨ isBranch y then W else 1) * (f y - f x)

private lemma lap_split (W : ℝ) (f : TV → ℝ) (x : TV) :
    lap W f x =
      (if x = .line 0 then 0 else edgeTerm W f x (parent x)) +
        ∑ y ∈ children x, edgeTerm W f x y := by
  classical
  have he : lap W f x = ∑ y ∈ neighbors x, edgeTerm W f x y := by
    rw [lap, neighborFinset_eq]
    apply Finset.sum_congr rfl
    intro y hy
    simp only [treeWeight, if_pos ((mem_neighbors x y).mp hy), edgeTerm]
  rw [he]
  by_cases hx : x = .line 0
  · simp [neighbors, hx]
  · have hp : parent x ∉ children x := by
      intro h
      have h₁ := depth_child h
      have h₂ := depth_parent x hx
      omega
    simp only [neighbors, if_neg hx, Finset.sum_insert hp]

private lemma lap_line (W r : ℝ) (x : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (n : ℕ) :
    lap W (profile r x F) (.line n) =
      horizontal x n + W * (r - 1) * x n +
        (if 0 < armLength n then F n 1 - x n else 0) := by
  classical
  rw [lap_split]
  cases n with
  | zero =>
    by_cases h : 0 < armLength 0 <;>
      simp [children, nextArm, h, edgeTerm, isBranch, profile, horizontal,
        parent, Finset.sum_insert] <;> ring
  | succ n =>
    by_cases h : 0 < armLength (n + 1) <;>
      simp [children, nextArm, h, edgeTerm, isBranch, profile, horizontal,
        parent, Finset.sum_insert] <;> ring

private lemma lap_branch (W r : ℝ) (x : ℕ → ℝ) (F : ℕ → ℕ → ℝ)
    (n : ℕ) (w : List Bool) :
    lap W (profile r x F) (.branch n w) =
      W * (1 + 2 * r ^ 2 - 3 * r) * (x n * r ^ w.length) := by
  classical
  rw [lap_split]
  cases w <;>
    simp [children, parent, edgeTerm, isBranch, profile, Finset.sum_insert,
      pow_succ] <;> ring

private lemma lap_arm (W r : ℝ) (x : ℕ → ℝ) (F : ℕ → ℕ → ℝ)
    (hF : ∀ n, F n 0 = x n) (n j : ℕ) (hj : j < armLength n) :
    lap W (profile r x F) (.arm n j hj) =
      F n j - F n (j + 1) +
        (if j + 1 < armLength n then F n (j + 2) - F n (j + 1) else 0) := by
  classical
  rw [lap_split]
  cases j with
  | zero =>
    by_cases h : 1 < armLength n <;>
      simp [children, nextArm, parent, edgeTerm, isBranch, profile, hF, h]
  | succ j =>
    by_cases h : j + 1 + 1 < armLength n <;>
      simp [children, nextArm, parent, edgeTerm, isBranch, profile, h]

private def originMass (v : TV) : ℝ :=
  if v = .line 0 then 1 else 0

private def heat (ε W : ℝ) (hε : 0 < ε) (hW : W = 1 ∨ W = 1 + ε)
    (t : ℝ) : ℝ :=
  graphL2HeatKernel TG (treeWeight W) 5 (1 + ε) (by linarith)
    treeDegree (treeWeight_bound ε W hε hW) t (.line 0) (.line 0)

private def transition (C W : ℝ) (f : TV → ℝ) (x : TV) : ℝ :=
  C * f x + lap W f x

private lemma transition_mono (ε W : ℝ) (hε : 0 < ε)
    (hW : W = 1 ∨ W = 1 + ε) {f g : TV → ℝ} (h : ∀ x, f x ≤ g x)
    (x : TV) :
    transition (5 * (1 + ε)) W f x ≤ transition (5 * (1 + ε)) W g x := by
  have hw : 0 ≤ W := by rcases hW with e | e <;> linarith
  have hx : 0 ≤ g x - f x := sub_nonneg.mpr (h x)
  have he : 0 ≤ 1 + ε := by linarith
  have hs :
      (∑ y ∈ TG.neighborFinset x,
        treeWeight W x y * (f y - f x)) ≤
      ∑ y ∈ TG.neighborFinset x,
        (treeWeight W x y * (g y - g x) + (1 + ε) * (g x - f x)) := by
    apply Finset.sum_le_sum
    intro y _
    have ha := treeWeight_nonneg W hw x y
    have hb := le_trans (le_abs_self _) (treeWeight_bound ε W hε hW x y)
    have h₁ := mul_nonneg ha (sub_nonneg.mpr (h y))
    have h₂ := mul_nonneg (sub_nonneg.mpr hb) hx
    nlinarith
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  have hcard : ((TG.neighborFinset x).card : ℝ) ≤ 5 := by
    exact_mod_cast treeDegree x
  have hc := mul_le_mul_of_nonneg_right hcard (mul_nonneg he hx)
  unfold transition lap
  linarith

private lemma transition_mul (C W d : ℝ) (f : TV → ℝ) (x : TV) :
    transition C W (fun y => d * f y) x = d * transition C W f x := by
  unfold transition lap
  rw [mul_add, Finset.mul_sum]
  have h :
      (∑ y ∈ TG.neighborFinset x, treeWeight W x y * (d * f y - d * f x)) =
        ∑ y ∈ TG.neighborFinset x, d * (treeWeight W x y * (f y - f x)) := by
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [h]
  ring

private def iterates (C W : ℝ) (f : TV → ℝ) : ℕ → TV → ℝ
  | 0 => f
  | k + 1 => transition C W (iterates C W f k)

private lemma iterate_lower (ε W μ : ℝ) (hε : 0 < ε)
    (hW : W = 1 ∨ W = 1 + ε)
    (hμ : μ ≤ 5 * (1 + ε)) (f : TV → ℝ)
    (hf : ∀ x, -μ * f x ≤ lap W f x) (k : ℕ) (x : TV) :
    (5 * (1 + ε) - μ) ^ k * f x ≤ iterates (5 * (1 + ε)) W f k x := by
  induction k generalizing x with
  | zero => simp [iterates]
  | succ k ih =>
    rw [iterates, pow_succ, mul_assoc]
    have h₁ := transition_mono ε W hε hW ih x
    rw [transition_mul] at h₁
    apply le_trans _ h₁
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hμ) k)
    unfold transition
    linarith [hf x]

private lemma iterate_upper (ε W μ : ℝ) (hε : 0 < ε)
    (hW : W = 1 ∨ W = 1 + ε)
    (hμ₀ : 0 ≤ μ) (hμ : μ ≤ 5 * (1 + ε))
    (D S : TV → ℝ)
    (hinit : ∀ x, originMass x ≤ D x + S x)
    (hbar : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ x,
      lap W (fun y => D y + θ * S y) x ≤ -μ * θ * S x)
    (k : ℕ) (x : TV) :
    iterates (5 * (1 + ε)) W originMass k x ≤
      (5 * (1 + ε)) ^ k * D x + (5 * (1 + ε) - μ) ^ k * S x := by
  let C := 5 * (1 + ε)
  have hC : 0 < C := by unfold C; positivity
  change iterates C W originMass k x ≤ C ^ k * D x + (C - μ) ^ k * S x
  induction k generalizing x with
  | zero => simpa [iterates] using hinit x
  | succ k ih =>
    let θ := (C - μ) ^ k / C ^ k
    have hCk : 0 < C ^ k := pow_pos hC k
    have hdiff : 0 ≤ C - μ := sub_nonneg.mpr hμ
    have hθ : 0 ≤ θ := div_nonneg (pow_nonneg hdiff k) hCk.le
    have hθ' : θ ≤ 1 := by
      apply (div_le_one hCk).mpr
      exact pow_le_pow_left₀ hdiff (sub_le_self C hμ₀) k
    have hprod : C ^ k * θ = (C - μ) ^ k := by
      unfold θ
      field_simp
    have hstep : ∀ y, iterates C W originMass k y ≤
        C ^ k * (D y + θ * S y) := by
      intro y
      rw [mul_add, ← mul_assoc, hprod]
      exact ih y
    have h₁ := transition_mono ε W hε hW hstep x
    change transition C W (iterates C W originMass k) x ≤
      transition C W (fun y => C ^ k * (D y + θ * S y)) x at h₁
    rw [transition_mul] at h₁
    rw [iterates]
    apply le_trans h₁
    have h₂ := mul_le_mul_of_nonneg_left (hbar θ hθ hθ' x) hCk.le
    unfold transition
    rw [pow_succ, pow_succ, ← hprod]
    linarith

private abbrev TreeSpace := lp (fun _ : TV => ℝ) 2

private abbrev TreeOp := TreeSpace →L[ℝ] TreeSpace

private def treeGen (ε W : ℝ) (hε : 0 < ε) (hW : W = 1 ∨ W = 1 + ε) :
    TreeOp :=
  graphL2Generator TG (treeWeight W) 5 (1 + ε) (by linarith)
    treeDegree (treeWeight_bound ε W hε hW)

private def spike (x : TV) (a : ℝ) : TreeSpace := lp.single 2 x a

private lemma spike_apply (x y : TV) (a : ℝ) :
    spike x a y = if y = x then a else 0 := by
  change (Pi.single x a : TV → ℝ) y = _
  simp [Pi.single_apply]

private lemma spike_inner (x : TV) (a : ℝ) (f : TreeSpace) :
    inner ℝ (spike x a) f = a * f x := by
  unfold spike
  rw [lp.inner_single_left]
  simp [RCLike.inner_apply, mul_comm]

private lemma gen_apply (ε W : ℝ) (hε : 0 < ε) (hW : W = 1 ∨ W = 1 + ε)
    (f : TreeSpace) (x : TV) :
    treeGen ε W hε hW f x = lap W f x := rfl

private lemma gen_spike_off (ε W : ℝ) (hε : 0 < ε)
    (hW : W = 1 ∨ W = 1 + ε) (x y : TV) (a : ℝ) (h : x ≠ y) :
    treeGen ε W hε hW (spike y a) x = treeWeight W x y * a := by
  rw [gen_apply, lap, Finset.sum_eq_single y]
  · simp [spike_apply, h]
  · intro z _ hz
    simp [spike_apply, h, hz]
  · intro hy
    have hn : ¬ TG.Adj x y := by
      simpa only [SimpleGraph.mem_neighborFinset] using hy
    have hw := (treeWeight_on ε W hW).2.2 x y hn
    simp [hw]

private lemma gen_spike_diag (ε W : ℝ) (hε : 0 < ε)
    (hW : W = 1 ∨ W = 1 + ε) (x : TV) (a : ℝ) :
    treeGen ε W hε hW (spike x a) x =
      a * treeGen ε W hε hW (spike x 1) x := by
  rw [gen_apply, gen_apply, lap, lap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [spike_apply, if_true]
  split <;> ring

private lemma symmetric_extend (A : TreeOp) (f g : TreeSpace)
    (h : ∀ x a, inner ℝ (spike x a) (A g) = inner ℝ g (A (spike x a))) :
    inner ℝ f (A g) = inner ℝ g (A f) := by
  have hs : Filter.Tendsto (fun s : Finset TV => ∑ x ∈ s, spike x (f x))
      Filter.atTop (𝓝 f) := by
    exact lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) f
  have hl : Continuous (fun v : TreeSpace => inner ℝ v (A g)) := by fun_prop
  have hr : Continuous (fun v : TreeSpace => inner ℝ g (A v)) := by fun_prop
  apply tendsto_nhds_unique ((hl.tendsto f).comp hs)
  apply ((hr.tendsto f).comp hs).congr'
  filter_upwards with s
  simp only [Function.comp_apply, map_sum, inner_sum, sum_inner]
  exact Finset.sum_congr rfl (fun x _ => (h x (f x)).symm)

private lemma gen_symmetric (ε W : ℝ) (hε : 0 < ε)
    (hW : W = 1 ∨ W = 1 + ε) (f g : TreeSpace) :
    inner ℝ f (treeGen ε W hε hW g) =
      inner ℝ g (treeGen ε W hε hW f) := by
  apply symmetric_extend
  intro x a
  symm
  apply symmetric_extend
  intro y b
  rw [spike_inner, spike_inner]
  by_cases h : y = x
  · subst y
    rw [gen_spike_diag ε W hε hW x a, gen_spike_diag ε W hε hW x b]
    ring
  · rw [gen_spike_off ε W hε hW y x a h,
      gen_spike_off ε W hε hW x y b (fun e => h e.symm), treeWeight_symm W y x]
    ring

private lemma tree_exp_series {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x : A) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • x ^ k)
      (NormedSpace.exp x) := by
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x

private lemma treeOp_one_apply (g : TreeSpace) :
    (1 : TreeOp) g = g := rfl

private lemma treeOp_mul_apply (A B : TreeOp) (g : TreeSpace) :
    (A * B) g = A (B g) := rfl

private lemma treeOp_smul_apply (c : ℝ) (A : TreeOp) (g : TreeSpace) :
    (c • A) g = c • A g := rfl

private lemma treeOp_sum_apply (s : Finset ℕ) (F : ℕ → TreeOp) (g : TreeSpace) :
    (∑ k ∈ s, F k) g = ∑ k ∈ s, F k g := by
  let ev : TreeOp →+ TreeSpace :=
    { toFun := fun B => B g
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (∑ k ∈ s, F k) = ∑ k ∈ s, ev (F k)
  rw [map_sum]

private lemma treeOp_exp_add {A B : TreeOp} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B := by
  have hb (X : TreeOp) :
      X ∈ Metric.eball (0 : TreeOp) (NormedSpace.expSeries ℝ TreeOp).radius := by
    rw [NormedSpace.expSeries_radius_eq_top ℝ TreeOp, Metric.eball_top_eq_univ]
    exact Set.mem_univ _
  exact NormedSpace.exp_add_of_commute_of_mem_ball h (hb A) (hb B)

private lemma scalar_series (t c z : ℝ) :
    HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ) * (c ^ k * z))
      (Real.exp (t * c) * z) := by
  have h := (tree_exp_series (t * c)).mul_right z
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa only [smul_eq_mul, mul_pow, div_eq_mul_inv, mul_assoc, mul_comm,
    mul_left_comm] using h

private lemma op_series (A : TreeOp) (t : ℝ) (f g : TreeSpace) :
    HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ) *
      inner ℝ f ((A ^ k) g)) (inner ℝ f (NormedSpace.exp (t • A) g)) := by
  have hs : Filter.Tendsto (fun s : Finset ℕ =>
      ∑ k ∈ s, ((k.factorial : ℝ)⁻¹) • (t • A) ^ k)
      Filter.atTop (𝓝 (NormedSpace.exp (t • A))) :=
    tree_exp_series (t • A)
  have hc : Continuous (fun B : TreeOp => inner ℝ f (B g)) := by fun_prop
  have h := (hc.tendsto _).comp hs
  change Filter.Tendsto (fun s : Finset ℕ =>
    ∑ k ∈ s, t ^ k / (k.factorial : ℝ) * inner ℝ f ((A ^ k) g))
      Filter.atTop _
  simpa only [Function.comp_def, treeOp_sum_apply, inner_sum,
    smul_pow, treeOp_smul_apply, inner_smul_right,
    div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

private lemma op_exp_symmetric (A : TreeOp)
    (hA : ∀ f g, inner ℝ f (A g) = inner ℝ g (A f))
    (t : ℝ) (f g : TreeSpace) :
    inner ℝ f (NormedSpace.exp (t • A) g) =
      inner ℝ g (NormedSpace.exp (t • A) f) := by
  have hp (k : ℕ) (x y : TreeSpace) :
      inner ℝ x ((A ^ k) y) = inner ℝ y ((A ^ k) x) := by
    induction k generalizing x y with
    | zero =>
      simp only [pow_zero, treeOp_one_apply]
      exact real_inner_comm _ _
    | succ k ih =>
      calc
        _ = inner ℝ x (A ((A ^ k) y)) := by
          rw [pow_succ', treeOp_mul_apply]
        _ = inner ℝ ((A ^ k) y) (A x) := hA _ _
        _ = inner ℝ (A x) ((A ^ k) y) := real_inner_comm _ _
        _ = inner ℝ y ((A ^ k) (A x)) := ih _ _
        _ = _ := by rw [pow_succ, treeOp_mul_apply]
  have h := op_series A t f g
  have he : (fun k : ℕ => t ^ k / (k.factorial : ℝ) *
      inner ℝ f ((A ^ k) g)) =
      (fun k : ℕ => t ^ k / (k.factorial : ℝ) *
      inner ℝ g ((A ^ k) f)) := by
    funext k
    rw [hp k f g]
  rw [he] at h
  exact h.unique (op_series A t g f)

private lemma shifted_series (A : TreeOp) (C t : ℝ) (f g : TreeSpace) :
    HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ) *
      inner ℝ f (((C • (1 : TreeOp) + A) ^ k) g))
      (Real.exp (t * C) * inner ℝ f (NormedSpace.exp (t • A) g)) := by
  have hscalar (z : TreeSpace) :
      inner ℝ f (NormedSpace.exp (t • (C • (1 : TreeOp))) z) =
        Real.exp (t * C) * inner ℝ f z := by
    have h := op_series (C • (1 : TreeOp)) t f z
    simp only [smul_pow, one_pow, treeOp_smul_apply,
      treeOp_one_apply, inner_smul_right] at h
    exact h.unique (scalar_series t C (inner ℝ f z))
  have hc : Commute (t • (C • (1 : TreeOp))) (t • A) := by
    show (t • (C • (1 : TreeOp))) * (t • A) =
      (t • A) * (t • (C • (1 : TreeOp)))
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    simp [smul_smul, mul_comm, mul_left_comm]
  have h := op_series (C • (1 : TreeOp) + A) t f g
  rw [smul_add, treeOp_exp_add hc,
    treeOp_mul_apply, hscalar] at h
  exact h

private lemma iterates_series (ε W C t : ℝ) (hε : 0 < ε)
    (hW : W = 1 ∨ W = 1 + ε) (f : TreeSpace) :
    HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ) *
      iterates C W f k (.line 0))
      (Real.exp (t * C) *
        (NormedSpace.exp (t • treeGen ε W hε hW) f) (.line 0)) := by
  let A := treeGen ε W hε hW
  let B := C • (1 : TreeOp) + A
  have hp (k : ℕ) : (fun x => ((B ^ k) f) x) = iterates C W f k := by
    induction k with
    | zero =>
      funext x
      simp [iterates]
    | succ k ih =>
      funext x
      rw [pow_succ', treeOp_mul_apply, iterates]
      change transition C W (fun y => ((B ^ k) f) y) x = _
      rw [ih]
  have h := shifted_series A C t (spike (.line 0) 1) f
  simp only [spike_inner, one_mul] at h
  have he (k : ℕ) : ((B ^ k) f) (.line 0) =
      iterates C W f k (.line 0) := congrFun (hp k) _
  change HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ) *
    ((B ^ k) f) (.line 0)) _ at h
  simp_rw [he] at h
  exact h

private lemma heat_upper_of_barrier (ε W μ : ℝ) (hε : 0 < ε)
    (hW : W = 1 ∨ W = 1 + ε)
    (hμ₀ : 0 ≤ μ) (hμ : μ ≤ 5 * (1 + ε))
    (D S : TV → ℝ)
    (hinit : ∀ x, originMass x ≤ D x + S x)
    (hbar : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ x,
      lap W (fun y => D y + θ * S y) x ≤ -μ * θ * S x)
    (t : ℝ) (ht : 0 ≤ t) :
    heat ε W hε hW t ≤ D (.line 0) + Real.exp (-μ * t) * S (.line 0) := by
  let C := 5 * (1 + ε)
  let o := TV.line 0
  have hi := iterate_upper ε W μ hε hW hμ₀ hμ D S hinit hbar
  have hs := iterates_series ε W C t hε hW (spike o 1)
  have ho : (fun x => spike o 1 x) = originMass := by
    funext x
    simp [spike_apply, originMass, o]
  change HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ) *
    iterates C W (fun x => spike o 1 x) k o)
    (Real.exp (t * C) * heat ε W hε hW t) at hs
  rw [ho] at hs
  have hu := (scalar_series t C (D o)).add (scalar_series t (C - μ) (S o))
  have hle : Real.exp (t * C) * heat ε W hε hW t ≤
      Real.exp (t * C) * D o + Real.exp (t * (C - μ)) * S o := by
    apply hasSum_le _ hs hu
    intro k
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hi k o) (by positivity)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (t * C))
  rw [mul_add, ← mul_assoc (Real.exp (t * C)) (Real.exp (-μ * t)),
    ← Real.exp_add, show t * C + -μ * t = t * (C - μ) by ring]
  exact hle

private lemma heat_lower_of_barrier (ε W μ M : ℝ) (hε : 0 < ε)
    (hW : W = 1 ∨ W = 1 + ε)
    (hμ : μ ≤ 5 * (1 + ε))
    (f : TV → ℝ) (hf : ∀ x, -μ * f x ≤ lap W f x)
    (hf₀ : 0 ≤ f (.line 0))
    (hM : ∀ s : Finset TV, ∑ x ∈ s, f x ^ 2 ≤ M)
    (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-μ * t) * f (.line 0) ^ 2 ≤ M * heat ε W hε hW t := by
  let C := 5 * (1 + ε)
  let u := t / 2
  let o := TV.line 0
  let A := treeGen ε W hε hW
  let P := NormedSpace.exp (u • A)
  let d := spike o 1
  have hu : 0 ≤ u := by unfold u; positivity
  have hsum : Summable (fun x => f x ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hM
  have hmem : Memℓp f 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simpa [Real.norm_eq_abs, sq_abs] using hsum
  let g : TreeSpace := ⟨f, hmem⟩
  have hnorm : ‖g‖ ^ 2 ≤ M := by
    have he := lp.norm_rpow_eq_tsum
      (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) g
    have he' : ‖g‖ ^ 2 = ∑' x, f x ^ 2 := by
      simpa [g, Real.norm_eq_abs, sq_abs] using he
    rw [he']
    exact hsum.tsum_le_of_sum_le hM
  have hi := iterate_lower ε W μ hε hW hμ f hf
  have hs := iterates_series ε W C u hε hW g
  have hle : Real.exp (u * (C - μ)) * f o ≤
      Real.exp (u * C) * P g o := by
    apply hasSum_le _ (scalar_series u (C - μ) (f o)) hs
    intro k
    exact mul_le_mul_of_nonneg_left (hi k o) (by positivity)
  have hpoint : Real.exp (-μ * u) * f o ≤ P g o := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (u * C))
    rw [← mul_assoc, ← Real.exp_add,
      show u * C + -μ * u = u * (C - μ) by ring]
    exact hle
  have hsym (x y : TreeSpace) : inner ℝ x (P y) = inner ℝ y (P x) :=
    op_exp_symmetric A (gen_symmetric ε W hε hW) u x y
  have heval (x : TreeSpace) : inner ℝ d x = x o := by
    simp [d, spike_inner]
  have hdiag : heat ε W hε hW t = ‖P d‖ ^ 2 := by
    have he : NormedSpace.exp (t • A) = P * P := by
      have htu : t • A = u • A + u • A := by
        rw [← add_smul, show u + u = t by unfold u; ring]
      rw [htu, treeOp_exp_add (Commute.refl _)]
    change (NormedSpace.exp (t • A) d) o = _
    rw [he, treeOp_mul_apply, ← heval, hsym,
      real_inner_self_eq_norm_sq]
  have hcs : Real.exp (-μ * u) * f o ≤ ‖g‖ * ‖P d‖ := by
    apply le_trans hpoint
    rw [← heval, hsym]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hsq := pow_le_pow_left₀
    (mul_nonneg (Real.exp_pos _).le hf₀) hcs 2
  rw [mul_pow, mul_pow] at hsq
  have hexp : Real.exp (-μ * u) ^ 2 = Real.exp (-μ * t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    unfold u
    ring
  rw [hexp] at hsq
  rw [hdiag]
  exact le_trans hsq (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _))

private lemma choose_rates (ε : ℝ) (hε : 0 < ε) :
    ∃ q a : ℝ, 0 < q ∧ q < a ∧ a < 1 / 2 ∧
      q⁻¹ + q - 2 < (1 + ε) * q := by
  let d := ε / (16 * (1 + ε))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < 1 / 16 := by
    unfold d
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
    linarith
  have hed : 16 * (1 + ε) * d = ε := by
    unfold d
    field_simp
  let q := 1 / 2 - d
  have hq : 0 < q := by unfold q; linarith
  have hi : q⁻¹ ≤ 2 + 8 * d := by
    rw [← one_div, div_le_iff₀ hq]
    unfold q
    nlinarith
  refine ⟨q, 1 / 2 - d / 2, hq, ?_, ?_, ?_⟩
  · unfold q
    linarith
  · linarith
  · have he : 0 < ε * d := mul_pos hε hd
    change q⁻¹ + (1 / 2 - d) - 2 < (1 + ε) * (1 / 2 - d)
    linarith

private lemma choose_slack (ε q : ℝ) (hε : 0 < ε) (hq : 0 < q)
    (hq' : q < 1 / 2) (hgap : q⁻¹ + q - 2 < (1 + ε) * q) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      q⁻¹ + q - 2 + 4 * δ ≤ (1 + ε) * q ∧
      (1 + ε) * (1 + 2 * (1 - q) ^ 2 - 3 * (1 - q)) ≤ -δ := by
  let u := ((1 + ε) * q - (q⁻¹ + q - 2)) / 4
  let v := -((1 + ε) * (1 + 2 * (1 - q) ^ 2 - 3 * (1 - q)))
  have hu : 0 < u := by unfold u; linarith
  have hv : 0 < v := by
    have hb : 1 + 2 * (1 - q) ^ 2 - 3 * (1 - q) < 0 := by
      nlinarith [mul_pos hq (show 0 < 1 - 2 * q by linarith)]
    unfold v
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (by linarith) hb)
  let δ := min 1 (min u v)
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hu hv)
  have h₁ : δ ≤ 1 := min_le_left _ _
  have h₂ : δ ≤ u := le_trans (min_le_right _ _) (min_le_left _ _)
  have h₃ : δ ≤ v := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨δ, hδ, h₁, ?_, ?_⟩
  · unfold u at h₂
    linarith
  · unfold v at h₃
    linarith

private def lowerLine (a : ℝ) (N n : ℕ) : ℝ :=
  if n ≤ N then a ^ (N - n) else 0

private def lowerShape (m : ℝ) (j : ℕ) : ℝ :=
  1 + 6 * (j : ℝ) - 2 * (j : ℝ) ^ 3 / m ^ 2

private def lowerArm (a : ℝ) (N n j : ℕ) : ℝ :=
  if n = N then lowerShape ((N : ℝ) ^ 2) j else lowerLine a N n

private def lowerTest (a : ℝ) (N : ℕ) : TV → ℝ :=
  profile a (lowerLine a N) (lowerArm a N)

private lemma lowerLine_nonneg (a : ℝ) (ha : 0 < a) (N n : ℕ) :
    0 ≤ lowerLine a N n := by
  unfold lowerLine
  split <;> positivity

private lemma lowerLine_le_one (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2)
    (N n : ℕ) : lowerLine a N n ≤ 1 := by
  unfold lowerLine
  split
  · exact pow_le_one₀ ha.le (by linarith)
  · norm_num

private lemma lowerArm_zero (a : ℝ) (N n : ℕ) :
    lowerArm a N n 0 = lowerLine a N n := by
  by_cases h : n = N
  · subst n
    simp [lowerArm, lowerLine, lowerShape]
  · simp [lowerArm, h]

private lemma lowerShape_bounds (m : ℝ) (hm : 1 ≤ m) (j : ℕ)
    (hj : (j : ℝ) ≤ m) :
    1 + 4 * (j : ℝ) ≤ lowerShape m j ∧ lowerShape m j ≤ 1 + 6 * m := by
  have hm₀ : 0 < m := by linarith
  have hj₀ : 0 ≤ (j : ℝ) := by positivity
  have hs : (j : ℝ) ^ 2 ≤ m ^ 2 := by nlinarith
  have hd : 2 * (j : ℝ) ^ 3 / m ^ 2 ≤ 2 * (j : ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < m ^ 2)]
    nlinarith [mul_le_mul_of_nonneg_left hs hj₀]
  have hn : 0 ≤ 2 * (j : ℝ) ^ 3 / m ^ 2 := by positivity
  unfold lowerShape
  constructor <;> linarith

private lemma lowerShape_interior (m : ℝ) (hm : 1 ≤ m) (j : ℕ)
    (hj : ((j + 1 : ℕ) : ℝ) ≤ m) :
    -(3 / m ^ 2) * lowerShape m (j + 1) ≤
      lowerShape m j - lowerShape m (j + 1) +
        (lowerShape m (j + 2) - lowerShape m (j + 1)) := by
  have hm₀ : 0 < m := by linarith
  have h := (lowerShape_bounds m hm (j + 1) hj).1
  have he :
      lowerShape m j - lowerShape m (j + 1) +
          (lowerShape m (j + 2) - lowerShape m (j + 1)) =
        -(12 * ((j : ℝ) + 1)) / m ^ 2 := by
    unfold lowerShape
    push_cast
    ring
  rw [he]
  push_cast at h
  have hs : 12 * ((j : ℝ) + 1) ≤ 3 * lowerShape m (j + 1) := by
    push_cast at *
    linarith
  field_simp
  linarith

private lemma lowerShape_end (m : ℝ) (hm : 1 ≤ m) (j : ℕ)
    (hj : (j : ℝ) + 1 = m) :
    -(3 / m ^ 2) * lowerShape m (j + 1) ≤
      lowerShape m j - lowerShape m (j + 1) := by
  have hm₀ : 0 < m := by linarith
  have hj' : (j : ℝ) = m - 1 := by linarith
  unfold lowerShape
  push_cast
  rw [hj']
  field_simp
  nlinarith

private lemma lowerLine_prev (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2)
    (N n : ℕ) (hn : n ≤ N) :
    a * lowerLine a N n ≤ lowerLine a N (n - 1) := by
  cases n with
  | zero =>
    simp only [Nat.zero_sub]
    exact mul_le_of_le_one_left (lowerLine_nonneg a ha N 0) (by linarith)
  | succ n =>
    simp only [Nat.succ_sub_one, lowerLine, if_pos hn, if_pos (show n ≤ N by omega)]
    rw [show N - n = N - (n + 1) + 1 by omega, pow_succ, mul_comm]

private lemma lowerLine_next (a : ℝ) (N n : ℕ) (hn : n < N) :
    lowerLine a N n = a * lowerLine a N (n + 1) := by
  simp only [lowerLine, if_pos hn.le, if_pos (show n + 1 ≤ N by omega)]
  rw [show N - n = N - (n + 1) + 1 by omega, pow_succ, mul_comm]

private lemma lower_line_subharmonic (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2)
    (i n : ℕ) :
    0 ≤ lap 1 (lowerTest a (scales i)) (.line n) := by
  let N := scales i
  have hN : 3 ≤ N := scales_ge i
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₂ : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  change 0 ≤ lap 1 (profile a (lowerLine a N) (lowerArm a N)) (.line n)
  rw [lap_line]
  unfold horizontal
  rcases lt_trichotomy n N with h | h | h
  · have ht : (if 0 < armLength n then lowerArm a N n 1 - lowerLine a N n else 0) = 0 := by
      simp [lowerArm, h.ne]
    rw [ht]
    have hp := lowerLine_prev a ha ha' N n h.le
    have hn := lowerLine_next a N n h
    have hpos := lowerLine_nonneg a ha N (n + 1)
    have hc : 0 ≤ 1 + 2 * a ^ 2 - 3 * a := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - a by linarith)
        (show 0 ≤ 1 - 2 * a by linarith)]
    have hmul := mul_nonneg hc hpos
    rw [hn] at hp ⊢
    linarith
  · subst n
    have ht : 0 < armLength N := by
      change 0 < armLength (scales i)
      rw [armLength_at]
      have := scales_ge i
      positivity
    have he : lowerLine a N N = 1 := by simp [lowerLine]
    have hf : 5 ≤ lowerArm a N N 1 := by
      simp only [lowerArm, if_true]
      have hb := (lowerShape_bounds ((N : ℝ) ^ 2) hN₂ 1 (by simpa using hN₂)).1
      norm_num at hb
      exact hb
    rw [if_pos ht, he]
    have hp := lowerLine_nonneg a ha N (N - 1)
    have hn := lowerLine_nonneg a ha N (N + 1)
    linarith
  · have he : lowerLine a N n = 0 := by simp [lowerLine, h.not_ge]
    have hf : lowerArm a N n 1 = 0 := by simp [lowerArm, h.ne', he]
    rw [he, hf]
    have hp := lowerLine_nonneg a ha N (n - 1)
    have hn := lowerLine_nonneg a ha N (n + 1)
    split <;> linarith

private lemma lower_subsolution (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2)
    (i : ℕ) (v : TV) :
    -(3 / (scales i : ℝ) ^ 4) * lowerTest a (scales i) v ≤
      lap 1 (lowerTest a (scales i)) v := by
  let N := scales i
  have hN : 3 ≤ N := scales_ge i
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₂ : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hμ : 0 ≤ 3 / (N : ℝ) ^ 4 := by positivity
  cases v with
  | line n =>
    apply le_trans _ (lower_line_subharmonic a ha ha' i n)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ)
      (lowerLine_nonneg a ha N n)
  | branch n w =>
    change -(3 / (N : ℝ) ^ 4) * (lowerLine a N n * a ^ (w.length + 1)) ≤
      lap 1 (profile a (lowerLine a N) (lowerArm a N)) (.branch n w)
    rw [lap_branch]
    have hx := lowerLine_nonneg a ha N n
    have hc : 0 ≤ 1 + 2 * a ^ 2 - 3 * a := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - a by linarith)
        (show 0 ≤ 1 - 2 * a by linarith)]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ)
      (by positivity)) (by positivity)
  | arm n j hj =>
    change -(3 / (N : ℝ) ^ 4) * lowerArm a N n (j + 1) ≤
      lap 1 (profile a (lowerLine a N) (lowerArm a N)) (.arm n j hj)
    rw [lap_arm _ _ _ _ (lowerArm_zero a N)]
    by_cases he : n = N
    · subst n
      have hlen : armLength N = N ^ 2 := armLength_at i
      have hj' : j + 1 ≤ N ^ 2 := by omega
      have hjr : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hj'
      simp only [lowerArm, if_true]
      rw [show (N : ℝ) ^ 4 = ((N : ℝ) ^ 2) ^ 2 by ring]
      split
      · exact lowerShape_interior _ hN₂ j hjr
      · next h =>
          rw [add_zero]
          have heq : j + 1 = N ^ 2 := by omega
          apply lowerShape_end _ hN₂ j
          exact_mod_cast heq
    · have hx := lowerLine_nonneg a ha N n
      have hn := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) hx
      simpa [lowerArm, he] using hn

private lemma sum_union_sq (f : TV → ℝ) (s t : Finset TV) :
    ∑ x ∈ s ∪ t, f x ^ 2 ≤ (∑ x ∈ s, f x ^ 2) + ∑ x ∈ t, f x ^ 2 := by
  have h : (∑ x ∈ s ∪ t, f x ^ 2) + (∑ x ∈ s ∩ t, f x ^ 2) =
      (∑ x ∈ s, f x ^ 2) + ∑ x ∈ t, f x ^ 2 :=
    Finset.sum_union_inter
  have hn : 0 ≤ ∑ x ∈ s ∩ t, f x ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

private def branchBlock (n : ℕ) (w : List Bool) : ℕ → Finset TV
  | 0 => {.branch n w}
  | k + 1 => {.branch n w} ∪
      (branchBlock n (w ++ [false]) k ∪ branchBlock n (w ++ [true]) k)

private lemma branchBlock_mem (n k : ℕ) (w v : List Bool)
    (hv : v.length ≤ k) :
    TV.branch n (w ++ v) ∈ branchBlock n w k := by
  induction k generalizing w v with
  | zero =>
    have h : v = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h, branchBlock]
  | succ k ih =>
    cases v with
    | nil => simp [branchBlock]
    | cons b v =>
      have hv' : v.length ≤ k := by simpa using hv
      rw [branchBlock]
      apply Finset.mem_union.mpr
      right
      rw [Finset.mem_union]
      cases b
      · left
        simpa using ih (w ++ [false]) v hv'
      · right
        simpa using ih (w ++ [true]) v hv'

private lemma branchBlock_bound (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2)
    (N n k : ℕ) (w : List Bool) :
    ∑ x ∈ branchBlock n w k, lowerTest a N x ^ 2 ≤
      2 * (lowerLine a N n * a ^ (w.length + 1)) ^ 2 := by
  induction k generalizing w with
  | zero =>
    simp only [branchBlock, Finset.sum_singleton, lowerTest, profile]
    nlinarith [sq_nonneg (lowerLine a N n * a ^ (w.length + 1))]
  | succ k ih =>
    rw [branchBlock]
    apply le_trans (sum_union_sq _ _ _)
    apply le_trans (add_le_add le_rfl (sum_union_sq _ _ _))
    apply le_trans (add_le_add le_rfl
      (add_le_add (ih (w ++ [false])) (ih (w ++ [true]))))
    simp only [Finset.sum_singleton, lowerTest, profile, List.length_append,
      List.length_cons, List.length_nil, zero_add]
    rw [pow_succ a (w.length + 1)]
    have hc : 0 ≤ 1 - 4 * a ^ 2 := by nlinarith
    have hm := mul_nonneg hc (sq_nonneg (lowerLine a N n * a ^ (w.length + 1)))
    linarith

private def armBlock (n : ℕ) : Finset TV :=
  Finset.univ.image (fun j : Fin (armLength n) => TV.arm n j.val j.isLt)

private def columnBlock (n k : ℕ) : Finset TV :=
  ({TV.line n} ∪ branchBlock n [] k) ∪ armBlock n

private lemma armBlock_bound (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2)
    (N n : ℕ) (hN : 1 ≤ (N : ℝ)) (hn : n ≤ N) :
    ∑ x ∈ armBlock n, lowerTest a N x ^ 2 ≤
      (N : ℝ) ^ 2 + (if n = N then 49 * (N : ℝ) ^ 6 else 0) := by
  have hN₂ : 1 ≤ (N : ℝ) ^ 2 := by nlinarith
  have hl : armLength n ≤ N ^ 2 :=
    le_trans (armLength_le n) (Nat.pow_le_pow_left hn 2)
  have hlr : (armLength n : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hl
  have hinj : Set.InjOn (fun j : Fin (armLength n) => TV.arm n j.val j.isLt)
      (↑(Finset.univ : Finset (Fin (armLength n))) : Set (Fin (armLength n))) := by
    intro j _ k _ h
    exact Fin.ext (by simpa using h)
  rw [armBlock, Finset.sum_image hinj]
  by_cases he : n = N
  · rw [if_pos he]
    apply le_trans (b := ∑ _j : Fin (armLength n), (7 * (N : ℝ) ^ 2) ^ 2)
    · apply Finset.sum_le_sum
      intro j _
      have hj : j.val + 1 ≤ N ^ 2 := le_trans j.isLt hl
      have hr : ((j.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hj
      have hb := lowerShape_bounds ((N : ℝ) ^ 2) hN₂ (j.val + 1) hr
      have hp : 0 ≤ ((j.val + 1 : ℕ) : ℝ) := by positivity
      simp only [lowerTest, profile, lowerArm, if_pos he]
      exact pow_le_pow_left₀ (by linarith [hb.1]) (by linarith [hb.2]) 2
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have hm := mul_le_mul_of_nonneg_right hlr
        (sq_nonneg (7 * (N : ℝ) ^ 2))
      linarith [sq_nonneg (N : ℝ)]
  · rw [if_neg he, add_zero]
    apply le_trans (b := ∑ _j : Fin (armLength n), (1 : ℝ))
    · apply Finset.sum_le_sum
      intro j _
      simp only [lowerTest, profile, lowerArm, if_neg he]
      exact pow_le_one₀ (lowerLine_nonneg a ha N n)
        (lowerLine_le_one a ha ha' N n)
    · simpa using hlr

private lemma columnBlock_bound (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2)
    (N n k : ℕ) (hN : 1 ≤ (N : ℝ)) (hn : n ≤ N) :
    ∑ x ∈ columnBlock n k, lowerTest a N x ^ 2 ≤
      (3 + (N : ℝ) ^ 2) + (if n = N then 49 * (N : ℝ) ^ 6 else 0) := by
  rw [columnBlock]
  apply le_trans (sum_union_sq _ _ _)
  apply le_trans (add_le_add (sum_union_sq _ _ _) (armBlock_bound a ha ha' N n hN hn))
  apply le_trans (add_le_add (add_le_add le_rfl
    (branchBlock_bound a ha ha' N n k [])) le_rfl)
  simp only [Finset.sum_singleton, lowerTest, profile, List.length_nil,
    zero_add, pow_one]
  have hx := lowerLine_nonneg a ha N n
  have hx' := lowerLine_le_one a ha ha' N n
  have h₁ : lowerLine a N n ^ 2 ≤ 1 := pow_le_one₀ hx hx'
  have h₂ : (lowerLine a N n * a) ^ 2 ≤ 1 := by
    apply pow_le_one₀ (mul_nonneg hx ha.le)
    exact le_trans (mul_le_of_le_one_right hx (by linarith)) hx'
  linarith

private lemma lowerTest_cover (a : ℝ) (N k : ℕ) (x : TV) (hx : depth x ≤ k)
    (hf : lowerTest a N x ≠ 0) :
    ∃ n ∈ Finset.range (N + 1), x ∈ columnBlock n k := by
  cases x with
  | line n =>
    have hn : n ≤ N := by
      by_contra h
      exact hf (by simp [lowerTest, profile, lowerLine, h])
    exact ⟨n, Finset.mem_range.mpr (by omega), by simp [columnBlock]⟩
  | branch n w =>
    have hn : n ≤ N := by
      by_contra h
      exact hf (by simp [lowerTest, profile, lowerLine, h])
    have hw : w.length ≤ k := by simp only [depth] at hx; omega
    refine ⟨n, Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    right
    simpa using branchBlock_mem n k [] w hw
  | arm n j hj =>
    have hn : n ≤ N := by
      by_contra h
      have he : n ≠ N := by omega
      exact hf (by simp [lowerTest, profile, lowerArm, he, lowerLine, h])
    refine ⟨n, Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩

private lemma lowerTest_norm (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2)
    (i : ℕ) (s : Finset TV) :
    ∑ x ∈ s, lowerTest a (scales i) x ^ 2 ≤ 60 * (scales i : ℝ) ^ 6 := by
  let N := scales i
  let k := s.sup depth
  let f := lowerTest a N
  have hN : 3 ≤ N := scales_ge i
  have hNr : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hc : ∑ x ∈ s, f x ^ 2 ≤
      ∑ n ∈ Finset.range (N + 1), ∑ x ∈ columnBlock n k, f x ^ 2 := by
    calc
      _ ≤ ∑ x ∈ s, ∑ n ∈ Finset.range (N + 1),
          if x ∈ columnBlock n k then f x ^ 2 else 0 := by
        apply Finset.sum_le_sum
        intro x hx
        have hnonneg (n : ℕ) (_ : n ∈ Finset.range (N + 1)) :
            0 ≤ if x ∈ columnBlock n k then f x ^ 2 else 0 := by
          split <;> positivity
        by_cases hf : f x = 0
        · simp [hf]
        · obtain ⟨n, hn, hxn⟩ := lowerTest_cover a N k x
            (Finset.le_sup (f := depth) hx) hf
          simpa only [if_pos hxn] using Finset.single_le_sum hnonneg hn
      _ ≤ _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro n _
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          exact (Finset.mem_filter.mp hx).2
        · intro x _ _
          exact sq_nonneg _
  apply le_trans hc
  apply le_trans (b := ∑ n ∈ Finset.range (N + 1),
    ((3 + (N : ℝ) ^ 2) + (if n = N then 49 * (N : ℝ) ^ 6 else 0)))
  · apply Finset.sum_le_sum
    intro n hn
    exact columnBlock_bound a ha ha' N n k hNr
      (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, if_true]
    push_cast
    have h₁ : (N : ℝ) ≤ (N : ℝ) ^ 6 := by
      simpa using pow_le_pow_right₀ hNr (by decide : 1 ≤ 6)
    have h₂ : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 6 :=
      pow_le_pow_right₀ hNr (by decide : 2 ≤ 6)
    have h₃ : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 6 :=
      pow_le_pow_right₀ hNr (by decide : 3 ≤ 6)
    have h₄ : 1 ≤ (N : ℝ) ^ 6 := one_le_pow₀ hNr
    linarith

private lemma lower_heat (ε a : ℝ) (hε : 0 < ε)
    (ha : 0 < a) (ha' : a < 1 / 2) (i : ℕ)
    (s : ℝ) (hs : 1 ≤ s) (hs' : s ≤ (scales i : ℝ) ^ 4) :
    Real.exp (-3) / 60 * ((scales i : ℝ) ^ 6)⁻¹ * (a ^ 2) ^ scales i ≤
      heat ε 1 hε (Or.inl rfl) s := by
  let N := scales i
  have hN : 3 ≤ N := scales_ge i
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₀ : (0 : ℝ) < N := by linarith
  have hN₄ : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hNr
  have hμ : 3 / (N : ℝ) ^ 4 ≤ 5 * (1 + ε) := by
    have h : 3 / (N : ℝ) ^ 4 ≤ 3 := by
      rw [div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ 4)]
      linarith
    linarith
  have ho : lowerTest a N (.line 0) = a ^ N := by
    simp [lowerTest, profile, lowerLine]
  have h := heat_lower_of_barrier ε 1 (3 / (N : ℝ) ^ 4)
    (60 * (N : ℝ) ^ 6) hε (Or.inl rfl) hμ (lowerTest a N)
    (lower_subsolution a ha ha' i) (by rw [ho]; positivity)
    (lowerTest_norm a ha ha' i) s (by linarith)
  rw [ho] at h
  have hexp : Real.exp (-3) ≤ Real.exp (-(3 / (N : ℝ) ^ 4) * s) := by
    apply Real.exp_le_exp.mpr
    have h₁ : 3 / (N : ℝ) ^ 4 * s ≤ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ 4)]
      change s ≤ (N : ℝ) ^ 4 at hs'
      linarith
    linarith
  have h₂ := le_trans (mul_le_mul_of_nonneg_right hexp (sq_nonneg (a ^ N))) h
  change Real.exp (-3) / 60 * ((N : ℝ) ^ 6)⁻¹ * (a ^ 2) ^ N ≤ _
  rw [← pow_mul, mul_comm 2 N, pow_mul]
  have h₃ : 0 < 60 * (N : ℝ) ^ 6 := by positivity
  calc
    _ = Real.exp (-3) * (a ^ N) ^ 2 / (60 * (N : ℝ) ^ 6) := by
      field_simp
    _ ≤ _ := (div_le_iff₀ h₃).mpr (by linarith)

private def stationaryLine (q δ : ℝ) (N n : ℕ) : ℝ :=
  q ^ (2 * N) / (δ * q) * (q ^ n + (q⁻¹) ^ n)

private def transientLine (q : ℝ) (N n : ℕ) : ℝ :=
  if n < N then q ^ n else 0

private def upperShape (δ : ℝ) (N n j : ℕ) : ℝ :=
  1 + δ / (N : ℝ) * ((2 * (armLength n : ℝ) - (j : ℝ)) * (j : ℝ))

private def stationaryTest (q δ : ℝ) (N : ℕ) : TV → ℝ :=
  profile (1 - q) (stationaryLine q δ N) (fun n _ => stationaryLine q δ N n)

private def transientTest (q δ : ℝ) (N : ℕ) : TV → ℝ :=
  profile (1 - q) (transientLine q N)
    (fun n j => transientLine q N n * upperShape δ N n j)

private lemma stationary_nonneg (q δ : ℝ) (hq : 0 < q) (hδ : 0 < δ)
    (N n : ℕ) : 0 ≤ stationaryLine q δ N n := by
  unfold stationaryLine
  positivity

private lemma transient_nonneg (q : ℝ) (hq : 0 < q) (N n : ℕ) :
    0 ≤ transientLine q N n := by
  unfold transientLine
  split <;> positivity

private lemma upperShape_nonneg (δ : ℝ) (hδ : 0 < δ) (N n j : ℕ)
    (hj : j ≤ armLength n) :
    0 ≤ upperShape δ N n j := by
  have hj' : (j : ℝ) ≤ (armLength n : ℝ) := by exact_mod_cast hj
  have h₁ : 0 ≤ 2 * (armLength n : ℝ) - (j : ℝ) := by linarith
  unfold upperShape
  positivity

private lemma upperShape_le_two (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (i n j : ℕ) (hn : n < scales i) :
    upperShape δ (scales i) n j ≤ 2 := by
  have hN := scales_ge i
  have hNr : 0 < (scales i : ℝ) := by
    exact_mod_cast (show 0 < scales i by omega)
  have hl : (armLength n : ℝ) ^ 2 ≤ (scales i : ℝ) := by
    exact_mod_cast armLength_earlier i n hn
  have hq : (2 * (armLength n : ℝ) - (j : ℝ)) * (j : ℝ) ≤
      (scales i : ℝ) := by
    nlinarith [sq_nonneg ((armLength n : ℝ) - (j : ℝ))]
  have hm := mul_le_mul_of_nonneg_left hq
    (show 0 ≤ δ / (scales i : ℝ) by positivity)
  rw [div_mul_cancel₀ _ hNr.ne'] at hm
  unfold upperShape
  linarith

private lemma upper_initial (q δ : ℝ) (hq : 0 < q) (hq' : q < 1 / 2)
    (hδ : 0 < δ) (i : ℕ) (v : TV) :
    originMass v ≤ stationaryTest q δ (scales i) v + transientTest q δ (scales i) v := by
  have hN := scales_ge i
  have hr : 0 ≤ 1 - q := by linarith
  cases v with
  | line n =>
    have hx := stationary_nonneg q δ hq hδ (scales i) n
    have hy := transient_nonneg q hq (scales i) n
    by_cases h : n = 0
    · subst n
      have h₀ : 0 < scales i := by omega
      simp [originMass, stationaryTest, transientTest, profile, transientLine, h₀]
      exact stationary_nonneg q δ hq hδ _ _
    · simp only [originMass, TV.line.injEq, if_neg h, stationaryTest,
        transientTest, profile]
      exact add_nonneg hx hy
  | branch n w =>
    have hx := stationary_nonneg q δ hq hδ (scales i) n
    have hy := transient_nonneg q hq (scales i) n
    simp only [originMass, reduceCtorEq, if_false, stationaryTest,
      transientTest, profile]
    positivity
  | arm n j hj =>
    have hx := stationary_nonneg q δ hq hδ (scales i) n
    have hy := transient_nonneg q hq (scales i) n
    have hz := upperShape_nonneg δ hδ (scales i) n (j + 1) hj
    simp only [originMass, reduceCtorEq, if_false, stationaryTest,
      transientTest, profile]
    positivity

private lemma stationary_horizontal (q δ : ℝ) (hq : 0 < q) (hδ : 0 < δ)
    (N n : ℕ) :
    horizontal (stationaryLine q δ N) n ≤
      (q⁻¹ + q - 2) * stationaryLine q δ N n := by
  cases n with
  | zero =>
    simp only [horizontal, stationaryLine, Nat.zero_sub, pow_zero, pow_one]
    have hh : 0 ≤ q⁻¹ + q - 2 := by
      rw [← one_div]
      field_simp
      nlinarith [sq_nonneg (q - 1)]
    have hc : 0 ≤ q ^ (2 * N) / (δ * q) := by positivity
    nlinarith [mul_nonneg hc hh]
  | succ n =>
    simp only [horizontal, stationaryLine, Nat.succ_sub_one]
    rw [pow_succ q (n + 1), pow_succ (q⁻¹) (n + 1),
      pow_succ q n, pow_succ (q⁻¹) n]
    apply le_of_eq
    field_simp
    <;> ring

private lemma transient_horizontal (q : ℝ) (hq : 0 < q) (hq' : q < 1 / 2)
    (N n : ℕ) (hN : 0 < N) :
    horizontal (transientLine q N) n ≤
      (q⁻¹ + q - 2) * transientLine q N n +
        (if n = N then q ^ (N - 1) else 0) := by
  rcases lt_trichotomy n N with hn | hn | hn
  · have hp : transientLine q N (n - 1) ≤ q⁻¹ * q ^ n := by
      rw [transientLine, if_pos (show n - 1 < N by omega)]
      cases n with
      | zero =>
        simp only [Nat.zero_sub, pow_zero, mul_one]
        rw [← one_div, le_div_iff₀ hq]
        linarith
      | succ n =>
        rw [Nat.succ_sub_one, pow_succ]
        apply le_of_eq
        field_simp
    have hu : transientLine q N (n + 1) ≤ q ^ n * q := by
      rw [transientLine, ← pow_succ]
      split
      · exact le_rfl
      · positivity
    unfold horizontal
    have he : transientLine q N n = q ^ n := by simp [transientLine, hn]
    rw [if_neg hn.ne, he]
    linarith
  · subst n
    unfold horizontal
    simp [transientLine, show N - 1 < N by omega]
  · unfold horizontal
    simp [transientLine, hn.ne', hn.not_ge, show ¬ n - 1 < N by omega,
      show ¬ n + 1 < N by omega, show ¬ n < N by omega]

private lemma upperShape_line (δ : ℝ) (hδ : 0 < δ)
    (i n : ℕ) (hn : n < scales i) :
    upperShape δ (scales i) n 1 - 1 ≤ 2 * δ := by
  have hl := armLength_earlier i n hn
  have hl' : armLength n ≤ scales i := by nlinarith
  have hlr : (armLength n : ℝ) ≤ (scales i : ℝ) := by exact_mod_cast hl'
  have hN := scales_ge i
  have hNr : 0 < (scales i : ℝ) := by exact_mod_cast (show 0 < scales i by omega)
  have h := mul_le_mul_of_nonneg_left
    (show 2 * (armLength n : ℝ) - 1 ≤ 2 * (scales i : ℝ) by linarith)
    (show 0 ≤ δ / (scales i : ℝ) by positivity)
  have he : δ / (scales i : ℝ) * (2 * (scales i : ℝ)) = 2 * δ := by
    field_simp
  unfold upperShape
  push_cast
  linarith

private lemma upperShape_arm (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (i n j : ℕ) (hn : n < scales i) (hj : j < armLength n) :
    upperShape δ (scales i) n j - upperShape δ (scales i) n (j + 1) +
        (if j + 1 < armLength n then
          upperShape δ (scales i) n (j + 2) - upperShape δ (scales i) n (j + 1)
        else 0) ≤
      -(δ / (2 * (scales i : ℝ))) * upperShape δ (scales i) n (j + 1) := by
  have hb := upperShape_le_two δ hδ hδ' i n (j + 1) hn
  have hd : 0 ≤ δ / (2 * (scales i : ℝ)) := by positivity
  have hm := mul_le_mul_of_nonneg_left hb hd
  have he : δ / (2 * (scales i : ℝ)) * 2 = δ / (scales i : ℝ) := by
    ring
  have h₁ : 0 ≤ δ / (scales i : ℝ) := by positivity
  apply le_trans _ (show -(δ / (scales i : ℝ)) ≤
      -(δ / (2 * (scales i : ℝ))) * upperShape δ (scales i) n (j + 1) by
    linarith)
  split
  · have heq :
        upperShape δ (scales i) n j - upperShape δ (scales i) n (j + 1) +
          (upperShape δ (scales i) n (j + 2) - upperShape δ (scales i) n (j + 1)) =
        -2 * (δ / (scales i : ℝ)) := by
      unfold upperShape
      push_cast
      ring
    rw [heq]
    linarith
  · next hj' =>
      have hl : armLength n = j + 1 := by omega
      unfold upperShape
      rw [hl]
      push_cast
      apply le_of_eq
      ring

private lemma lap_mix (W θ : ℝ) (D S : TV → ℝ) (x : TV) :
    lap W (fun y => D y + θ * S y) x = lap W D x + θ * lap W S x := by
  unfold lap
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring

private lemma stationary_boundary (q δ : ℝ) (hq : 0 < q) (hδ : 0 < δ)
    (N : ℕ) (hN : 0 < N) :
    q ^ (N - 1) ≤ δ * stationaryLine q δ N N := by
  have he : q ^ (N - 1) = q ^ N / q := by
    rw [eq_div_iff hq.ne', ← pow_succ, Nat.sub_add_cancel hN]
  have hpow : 0 < q ^ N := pow_pos hq N
  rw [he, stationaryLine, two_mul, pow_add, inv_pow]
  calc
    _ = δ * (q ^ N * q ^ N / (δ * q) * (q ^ N)⁻¹) := by
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_add_of_nonneg_left hpow.le

private lemma upper_line_estimate (ε q δ : ℝ)
    (hq : 0 < q) (hq' : q < 1 / 2) (hδ : 0 < δ)
    (hgap : q⁻¹ + q - 2 + 4 * δ ≤ (1 + ε) * q)
    (i n : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    lap (1 + ε) (stationaryTest q δ (scales i)) (.line n) +
      θ * lap (1 + ε) (transientTest q δ (scales i)) (.line n) ≤
      -(δ / (2 * (scales i : ℝ))) * θ *
        transientTest q δ (scales i) (.line n) := by
  let N := scales i
  let D := stationaryLine q δ N
  let S := transientLine q N
  let E := if n = N then q ^ (N - 1) else 0
  have hN : 3 ≤ N := scales_ge i
  have hN₀ : 0 < N := by omega
  have hNr : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hd : 0 ≤ D n := stationary_nonneg q δ hq hδ N n
  have hs : 0 ≤ S n := transient_nonneg q hq N n
  have hm : δ / (2 * (N : ℝ)) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have he : θ * E ≤ δ * D n := by
    by_cases hn : n = N
    · subst n
      simp only [E, if_true]
      exact le_trans (mul_le_of_le_one_left (by positivity) hθ')
        (stationary_boundary q δ hq hδ N hN₀)
    · simp only [E, if_neg hn, mul_zero]
      exact mul_nonneg hδ.le hd
  have hD : lap (1 + ε) (stationaryTest q δ N) (.line n) ≤
      -4 * δ * D n := by
    rw [stationaryTest, lap_line]
    simp only [sub_self, ite_self, add_zero]
    have hh := stationary_horizontal q δ hq hδ N n
    have hg := mul_le_mul_of_nonneg_right hgap hd
    unfold D at *
    linarith
  have hS : lap (1 + ε) (transientTest q δ N) (.line n) ≤
      -2 * δ * S n + E := by
    have ht :
        (if 0 < armLength n then S n * upperShape δ N n 1 - S n else 0) ≤
          2 * δ * S n := by
      split
      · by_cases hn : n < N
        · have hu := upperShape_line δ hδ i n hn
          change upperShape δ N n 1 - 1 ≤ 2 * δ at hu
          linarith [mul_le_mul_of_nonneg_right hu hs]
        · have hz : S n = 0 := by simp [S, transientLine, hn]
          rw [hz]
          ring_nf
          exact le_rfl
      · positivity
    have hh := transient_horizontal q hq hq' N n hN₀
    have hg := mul_le_mul_of_nonneg_right hgap hs
    rw [transientTest, lap_line]
    unfold S E at *
    linarith
  change lap (1 + ε) (stationaryTest q δ N) (.line n) +
    θ * lap (1 + ε) (transientTest q δ N) (.line n) ≤
      -(δ / (2 * (N : ℝ))) * θ * S n
  have h₁ := mul_le_mul_of_nonneg_left hS hθ
  have h₂ := mul_le_mul_of_nonneg_right hm (mul_nonneg hθ hs)
  have h₃ := mul_nonneg hδ.le hd
  have h₄ := mul_nonneg hδ.le (mul_nonneg hθ hs)
  linarith

private lemma upper_branch_estimate (ε q δ : ℝ)
    (hq : 0 < q) (hq' : q < 1 / 2) (hδ : 0 < δ)
    (hbranch : (1 + ε) * (1 + 2 * (1 - q) ^ 2 - 3 * (1 - q)) ≤ -δ)
    (i n : ℕ) (w : List Bool) (θ : ℝ) (hθ : 0 ≤ θ) :
    lap (1 + ε) (stationaryTest q δ (scales i)) (.branch n w) +
      θ * lap (1 + ε) (transientTest q δ (scales i)) (.branch n w) ≤
      -(δ / (2 * (scales i : ℝ))) * θ *
        transientTest q δ (scales i) (.branch n w) := by
  have hN := scales_ge i
  have hNr : 1 ≤ (scales i : ℝ) := by
    exact_mod_cast (show 1 ≤ scales i by omega)
  have hr : 0 ≤ 1 - q := by linarith
  have hd := stationary_nonneg q δ hq hδ (scales i) n
  have hs := transient_nonneg q hq (scales i) n
  have hm : δ / (2 * (scales i : ℝ)) * (1 - q) ≤ δ := by
    have h₁ : δ / (2 * (scales i : ℝ)) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact le_trans (mul_le_of_le_one_right (by positivity) (by linarith)) h₁
  have h₁ := mul_le_mul_of_nonneg_right hbranch
    (show 0 ≤ stationaryLine q δ (scales i) n * (1 - q) ^ w.length by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hbranch
    (show 0 ≤ θ * (transientLine q (scales i) n * (1 - q) ^ w.length) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ θ * (transientLine q (scales i) n * (1 - q) ^ w.length) by positivity)
  have h₄ : 0 ≤ δ * (stationaryLine q δ (scales i) n * (1 - q) ^ w.length) :=
    by positivity
  rw [stationaryTest, transientTest, lap_branch, lap_branch]
  simp only [profile, pow_succ]
  linarith

private lemma upper_arm_estimate (ε q δ : ℝ)
    (hq : 0 < q) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (i n j : ℕ) (hj : j < armLength n) (θ : ℝ) (hθ : 0 ≤ θ) :
    lap (1 + ε) (stationaryTest q δ (scales i)) (.arm n j hj) +
      θ * lap (1 + ε) (transientTest q δ (scales i)) (.arm n j hj) ≤
      -(δ / (2 * (scales i : ℝ))) * θ *
        transientTest q δ (scales i) (.arm n j hj) := by
  have hz : ∀ m, transientLine q (scales i) m * upperShape δ (scales i) m 0 =
      transientLine q (scales i) m := by
    intro m
    simp [upperShape]
  rw [stationaryTest, transientTest,
    lap_arm (1 + ε) (1 - q) (stationaryLine q δ (scales i))
      (fun m _ => stationaryLine q δ (scales i) m) (fun _ => rfl) n j hj,
    lap_arm (1 + ε) (1 - q) (transientLine q (scales i))
      (fun m k => transientLine q (scales i) m * upperShape δ (scales i) m k)
      hz n j hj]
  simp only [profile, sub_self, ite_self, add_zero, zero_add]
  by_cases hn : n < scales i
  · have hs := transient_nonneg q hq (scales i) n
    have h := upperShape_arm δ hδ hδ' i n j hn hj
    have hm := mul_le_mul_of_nonneg_left h (mul_nonneg hθ hs)
    by_cases he : j + 1 < armLength n
    · simp only [if_pos he] at hm ⊢
      linarith
    · simp only [if_neg he] at hm ⊢
      linarith
  · have he : transientLine q (scales i) n = 0 := by simp [transientLine, hn]
    simp [he]

private lemma upper_supersolution (ε q δ : ℝ) (hε : 0 < ε)
    (hq : 0 < q) (hq' : q < 1 / 2) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hgap : q⁻¹ + q - 2 + 4 * δ ≤ (1 + ε) * q)
    (hbranch : (1 + ε) * (1 + 2 * (1 - q) ^ 2 - 3 * (1 - q)) ≤ -δ)
    (i : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (v : TV) :
    lap (1 + ε) (fun y =>
        stationaryTest q δ (scales i) y + θ * transientTest q δ (scales i) y) v ≤
      -(δ / (2 * (scales i : ℝ))) * θ * transientTest q δ (scales i) v := by
  rw [lap_mix]
  cases v with
  | line n =>
    exact upper_line_estimate ε q δ hq hq' hδ hgap i n θ hθ hθ'
  | branch n w =>
    exact upper_branch_estimate ε q δ hq hq' hδ hbranch i n w θ hθ
  | arm n j hj =>
    exact upper_arm_estimate ε q δ hq hδ hδ' i n j hj θ hθ

private lemma upper_heat (ε q δ : ℝ) (hε : 0 < ε)
    (hq : 0 < q) (hq' : q < 1 / 2) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hgap : q⁻¹ + q - 2 + 4 * δ ≤ (1 + ε) * q)
    (hbranch : (1 + ε) * (1 + 2 * (1 - q) ^ 2 - 3 * (1 - q)) ≤ -δ)
    (i : ℕ) (t : ℝ) (ht : (scales i : ℝ) ^ 3 ≤ t) :
    heat ε (1 + ε) hε (Or.inr rfl) t ≤
      2 / (δ * q) * (q ^ 2) ^ scales i +
        Real.exp (-(δ / 2) * (scales i : ℝ) ^ 2) := by
  have hN := scales_ge i
  have hN₀ : 0 < scales i := by omega
  have hNr : (1 : ℝ) ≤ (scales i : ℝ) := by
    exact_mod_cast (show 1 ≤ scales i by omega)
  have hNpos : 0 < (scales i : ℝ) := by linarith
  have hμ : δ / (2 * (scales i : ℝ)) ≤ 5 * (1 + ε) := by
    have h₁ : δ / (2 * (scales i : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have ht₀ : 0 ≤ t := le_trans (by positivity) ht
  have h := heat_upper_of_barrier ε (1 + ε) (δ / (2 * (scales i : ℝ)))
    hε (Or.inr rfl) (by positivity) hμ
    (stationaryTest q δ (scales i)) (transientTest q δ (scales i))
    (upper_initial q δ hq hq' hδ i)
    (upper_supersolution ε q δ hε hq hq' hδ hδ' hgap hbranch i)
    t ht₀
  have hd :
      stationaryTest q δ (scales i) (.line 0) =
        2 / (δ * q) * (q ^ 2) ^ scales i := by
    simp only [stationaryTest, profile, stationaryLine, pow_zero, ← pow_mul]
    ring
  have hs : transientTest q δ (scales i) (.line 0) = 1 := by
    simp [transientTest, profile, transientLine, hN₀]
  rw [hd, hs, mul_one] at h
  apply le_trans h
  refine add_le_add le_rfl ?_
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ δ / (2 * (scales i : ℝ)) by positivity)
  have he : δ / (2 * (scales i : ℝ)) * (scales i : ℝ) ^ 3 =
      δ / 2 * (scales i : ℝ) ^ 2 := by
    field_simp
  linarith

private lemma exp_tail (q δ : ℝ) (hq : 0 < q) (hδ : 0 < δ) :
    ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i →
      Real.exp (-(δ / 2) * (scales i : ℝ) ^ 2) ≤ (q ^ 2) ^ scales i := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-(Real.log (q ^ 2)) / (δ / 2))
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1
    (scales_top.eventually (Filter.eventually_ge_atTop m))
  refine ⟨i₀, fun i hi => ?_⟩
  have hn : (m : ℝ) ≤ (scales i : ℝ) := by exact_mod_cast hi₀ i hi
  have hd : 0 < δ / 2 := by positivity
  have h₁ := (div_lt_iff₀ hd).mp (lt_of_lt_of_le hm hn)
  have h₂ := mul_le_mul_of_nonneg_left h₁.le
    (show 0 ≤ (scales i : ℝ) by positivity)
  have hq₂ : 0 < q ^ 2 := by positivity
  calc
    _ ≤ Real.exp ((scales i : ℝ) * Real.log (q ^ 2)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = (q ^ 2) ^ scales i := by
      rw [Real.exp_nat_mul, Real.exp_log hq₂]

private lemma compare_estimates (A B a q : ℝ)
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hq : 0 < q)
    (N : ℕ) (p₁ p₂ : ℝ)
    (h₁ : A * ((N : ℝ) ^ 6)⁻¹ * (a ^ 2) ^ N ≤ p₁)
    (h₂ : p₂ ≤ B * (q ^ 2) ^ N) :
    A / B * ((N : ℝ) ^ 6)⁻¹ * (a ^ 2 / q ^ 2) ^ N * p₂ ≤ p₁ := by
  apply le_trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  apply le_trans _ h₁
  rw [div_pow]
  apply le_of_eq
  have hqN : (q ^ 2) ^ N ≠ 0 := by positivity
  field_simp

/-- **Proposition 7.1 (`prop:tree`):** For every `ε > 0`, there exist a countable tree `G` of
degree at most `5`, two symmetric edge weights `a, b` taking values in `{1, 1 + ε}` on edges (and
`0` off edges), a vertex `o`, numbers `ϱ > 1`, `c > 0`, and positive integers `L_i → ∞` such that
for all `i`, all `1 ≤ s ≤ L_i^4`, and all `t ≥ L_i^3`,
`p_s^a(o, o) ≥ c * (L_i^6)⁻¹ * ϱ^{L_i} * p_t^b(o, o)`. -/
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
          graphL2HeatKernel G a 5 (1 + ε) (add_nonneg zero_le_one hε.le) hdeg ha_bdd s o o := by
  obtain ⟨q, a, hq, hqa, ha', hgap⟩ := choose_rates ε hε
  have ha : 0 < a := lt_trans hq hqa
  have hq' : q < 1 / 2 := lt_trans hqa ha'
  obtain ⟨δ, hδ, hδ', hgap', hbranch⟩ := choose_slack ε q hε hq hq' hgap
  obtain ⟨i₀, hi₀⟩ := exp_tail q δ hq hδ
  let A := Real.exp (-3) / 60
  let B := 2 / (δ * q) + 1
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  let L : ℕ → ℕ := fun i => scales (i + i₀)
  have hL : StrictMono L := by
    intro i j hij
    exact scales_strict (Nat.add_lt_add_right hij i₀)
  have hρ : 1 < a ^ 2 / q ^ 2 := by
    rw [lt_div_iff₀ (by positivity : 0 < q ^ 2)]
    nlinarith
  refine ⟨TV, inferInstance, inferInstance, TG, tvNeighbors,
    treeWeight 1, treeWeight (1 + ε), .line 0, a ^ 2 / q ^ 2, A / B, L,
    treeDegree, treeWeight_bound ε 1 hε (Or.inl rfl),
    treeWeight_bound ε (1 + ε) hε (Or.inr rfl),
    treeIsTree, treeWeight_on ε 1 (Or.inl rfl),
    treeWeight_on ε (1 + ε) (Or.inr rfl), hρ, div_pos hA hB,
    hL.tendsto_atTop, ?_, ?_⟩
  · intro i
    exact lt_of_lt_of_le (by decide : 0 < 3) (scales_ge (i + i₀))
  · intro i s t hs hs' ht
    have h₁ := lower_heat ε a hε ha ha' (i + i₀) s hs hs'
    have hu := upper_heat ε q δ hε hq hq' hδ hδ' hgap' hbranch
      (i + i₀) t ht
    have he := hi₀ (i + i₀) (by omega)
    have h₂ : heat ε (1 + ε) hε (Or.inr rfl) t ≤ B * (q ^ 2) ^ L i := by
      unfold B L
      linarith
    exact compare_estimates A B a q hA hB ha hq (L i)
      (heat ε 1 hε (Or.inl rfl) s) (heat ε (1 + ε) hε (Or.inr rfl) t) h₁ h₂

end

end HeatKernelQI

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatKernelQI.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Finite Continuous-Time Markov Chains and Killing at One Vertex (§4.3)

Establishes fundamental properties of `matExp` for finite-state continuous-time Markov generators
(nonnegativity, symmetry/reversibility, row sums, Duhamel perturbation formula, monotone
comparison, spectral decay from a positive superharmonic test function, and the FTC
superharmonic exit-probability bound) and proves **Lemma 4.5** (`lem:kill`).
-/

@[expose] public section

open scoped BigOperators

namespace HeatKernelQI

set_option maxHeartbeats 1000000

section

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def fmOp (M : Matrix V V ℝ) :
    (V → ℝ) →L[ℝ] (V → ℝ) :=
  (Matrix.toLin' M).toContinuousLinearMap

private noncomputable def fmCoeff (x y : V) :
    ((V → ℝ) →L[ℝ] (V → ℝ)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T : (V → ℝ) →L[ℝ] (V → ℝ) => T (Pi.single y (1 : ℝ)) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma fmCoeff_op (M : Matrix V V ℝ) (x y : V) :
    fmCoeff x y (fmOp M) = M x y := by
  change LinearMap.toMatrix' (Matrix.toLin' M) x y = M x y
  simp

private lemma fmCoeff_exp (M : Matrix V V ℝ) (x y : V) :
    fmCoeff x y (NormedSpace.exp (fmOp M)) = matExp M x y := by
  rfl

private lemma fmOp_inj {A B : Matrix V V ℝ} (h : fmOp A = fmOp B) :
    A = B := by
  ext x y
  simpa only [fmCoeff_op] using congrArg (fmCoeff x y) h

private lemma fmOp_zero :
    fmOp (0 : Matrix V V ℝ) = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  change Matrix.toLin' (0 : Matrix V V ℝ) f = 0
  simp

private lemma fmOp_one :
    fmOp (1 : Matrix V V ℝ) = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  change Matrix.toLin' (1 : Matrix V V ℝ) f = f
  simp

private lemma fmOp_add (A B : Matrix V V ℝ) :
    fmOp (A + B) = fmOp A + fmOp B := by
  apply ContinuousLinearMap.ext
  intro f
  change Matrix.toLin' (A + B) f = Matrix.toLin' A f + Matrix.toLin' B f
  simp

private lemma fmOp_smul (c : ℝ) (A : Matrix V V ℝ) :
    fmOp (c • A) = c • fmOp A := by
  apply ContinuousLinearMap.ext
  intro f
  change Matrix.toLin' (c • A) f = c • Matrix.toLin' A f
  simp

private lemma fmOp_mul (A B : Matrix V V ℝ) :
    fmOp (A * B) = fmOp A * fmOp B := by
  apply ContinuousLinearMap.ext
  intro f
  change (A * B).mulVec f = A.mulVec (B.mulVec f)
  rw [Matrix.mulVec_mulVec]

private lemma fmOp_pow (A : Matrix V V ℝ) (n : ℕ) :
    fmOp (A ^ n) = fmOp A ^ n := by
  induction n with
  | zero => simp only [pow_zero, fmOp_one]
  | succ n ih => rw [pow_succ, fmOp_mul, ih, pow_succ]

private lemma fmOp_exp (A : Matrix V V ℝ) :
    fmOp (matExp A) = NormedSpace.exp (fmOp A) := by
  apply ContinuousLinearMap.ext
  intro f
  change Matrix.toLin' (LinearMap.toMatrix'
    (NormedSpace.exp (fmOp A)).toLinearMap) f = NormedSpace.exp (fmOp A) f
  simp

private lemma fmExp_add_real {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] {X Y : E} (h : Commute X Y) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y := by
  first
  | apply NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h <;> simp <;> done
  | letI : NormedAlgebra ℚ E := by
      first
      | exact NormedAlgebra.restrictScalars ℚ ℝ E
      | exact
          { smul := fun q v => (q : ℝ) • v
            algebraMap := (algebraMap ℝ E).comp (algebraMap ℚ ℝ)
            commutes' := fun q v => Algebra.commutes (q : ℝ) v
            smul_def' := fun q v => Algebra.smul_def (q : ℝ) v
            norm_smul_le := fun q v => by
              change ‖(q : ℝ) • v‖ ≤ ‖q‖ * ‖v‖
              simpa using (norm_smul_le (q : ℝ) v) }
    exact NormedSpace.exp_add_of_commute h

private lemma fmExp_add_of_commute (A B : Matrix V V ℝ) (h : Commute A B) :
    matExp (A + B) = matExp A * matExp B := by
  apply fmOp_inj
  rw [fmOp_exp, fmOp_add, fmOp_mul, fmOp_exp, fmOp_exp]
  apply fmExp_add_real
  change fmOp A * fmOp B = fmOp B * fmOp A
  rw [← fmOp_mul, ← fmOp_mul, h.eq]

private lemma fmEntry_hasSum (M : Matrix V V ℝ) (x y : V) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (M ^ n) x y)
      (matExp M x y) := by
  let T := fmOp M
  have he : NormedSpace.exp T =
      ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • T ^ n := by
    exact congrFun (NormedSpace.exp_eq_tsum ℝ) T
  have hs : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ • T ^ n) := by
    by_contra hn
    have hz : NormedSpace.exp T = 0 := he.trans (tsum_eq_zero_of_not_summable hn)
    have hp : NormedSpace.exp T * NormedSpace.exp (-T) = 1 := by
      rw [← fmExp_add_real (Commute.refl T).neg_right,
        add_neg_cancel, NormedSpace.exp_zero]
    rw [hz, zero_mul] at hp
    have hc := congrArg (fmCoeff x x) hp
    rw [map_zero, ← fmOp_one, fmCoeff_op] at hc
    simpa using hc
  have h : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • T ^ n)
      (NormedSpace.exp T) := by
    rw [he]
    exact hs.hasSum
  have hc := h.map (fmCoeff x y) (fmCoeff x y).continuous
  simpa only [T, Function.comp_def, map_smul, ← fmOp_pow, fmCoeff_op,
    fmCoeff_exp, smul_eq_mul] using hc

private lemma fmSum_deriv {ι : Type*} [Fintype ι]
    {F : ι → ℝ → ℝ} {d : ι → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (F i) (d i) t) :
    HasDerivAt (fun u => ∑ i, F i u) (∑ i, d i) t := by
  classical
  suffices ∀ s : Finset ι, HasDerivAt (fun u => ∑ i ∈ s, F i u)
      (∑ i ∈ s, d i) t from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const t (0 : ℝ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private lemma fmSum_cont {ι : Type*} [Fintype ι]
    {F : ι → ℝ → ℝ} (h : ∀ i, Continuous (F i)) :
    Continuous (fun u => ∑ i, F i u) := by
  classical
  suffices ∀ s : Finset ι, Continuous (fun u => ∑ i ∈ s, F i u) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private lemma fmDeriv_zero (M : Matrix V V ℝ) (x y : V) :
    HasDerivAt (fun s : ℝ => matExp (s • M) x y) (M x y) 0 := by
  have hd : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • fmOp M))
      (fmOp M) 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] using
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (fmOp M) (0 : ℝ))
  have hc := (fmCoeff x y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  simpa only [Function.comp_def, ← fmOp_smul, fmCoeff_exp, fmCoeff_op] using hc

private lemma fmDeriv_shift (f : ℝ → ℝ) (d t : ℝ)
    (h : HasDerivAt (fun r => f (r + t)) d 0) :
    HasDerivAt f d t := by
  have h' : HasDerivAt (fun r => f (r + t)) d (t - t) := by
    rw [sub_self]
    exact h
  have hc : HasDerivAt
      ((fun r : ℝ => f (r + t)) ∘ (fun u : ℝ => u - t)) (d * 1) t := by
    apply HasDerivAt.comp
    · exact h'
    · exact (hasDerivAt_id' t).sub_const t
  simpa only [Function.comp_def, sub_add_cancel, mul_one] using hc

end

/-- `matExp 0 = 1`. -/
theorem matExp_zero {V : Type*} [Fintype V] [DecidableEq V] :
    matExp (0 : Matrix V V ℝ) = 1 := by
  apply fmOp_inj
  rw [fmOp_exp, fmOp_zero, NormedSpace.exp_zero, fmOp_one]

/-- Semigroup law for `matExp`: `matExp ((s + t) • M) = matExp (s • M) * matExp (t • M)`. -/
theorem matExp_smul_add {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (s t : ℝ) :
    matExp ((s + t) • M) = matExp (s • M) * matExp (t • M) := by
  rw [add_smul]
  apply fmExp_add_of_commute
  exact ((Commute.refl M).smul_left s).smul_right t

/-- Derivative of `t ↦ matExp (t • M) x y` is `(M * matExp (t • M)) x y` and `(matExp (t • M) * M) x y`. -/
theorem hasDerivAt_matExp_smul {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (t : ℝ) (x y : V) :
    HasDerivAt (fun s => matExp (s • M) x y) ((M * matExp (t • M)) x y) t ∧
    HasDerivAt (fun s => matExp (s • M) x y) ((matExp (t • M) * M) x y) t := by
  constructor
  · apply fmDeriv_shift
    simp only [matExp_smul_add, Matrix.mul_apply]
    apply fmSum_deriv
    intro z
    exact (fmDeriv_zero M x z).mul_const (matExp (t • M) z y)
  · apply fmDeriv_shift
    have he : ∀ r : ℝ, matExp ((r + t) • M) =
        matExp (t • M) * matExp (r • M) := by
      intro r
      rw [add_comm r t, matExp_smul_add]
    simp only [he, Matrix.mul_apply]
    apply fmSum_deriv
    intro z
    exact (fmDeriv_zero M z y).const_mul (matExp (t • M) x z)

/-- Transpose commutes with `matExp`. -/
theorem matExp_transpose {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    Matrix.transpose (matExp M) = matExp (Matrix.transpose M) := by
  ext x y
  rw [Matrix.transpose_apply, ← (fmEntry_hasSum M y x).tsum_eq,
    ← (fmEntry_hasSum (Matrix.transpose M) x y).tsum_eq]
  simp only [← Matrix.transpose_pow, Matrix.transpose_apply]

section

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma fmMul_nonneg (A B : Matrix V V ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    ∀ i j, 0 ≤ (A * B) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

private lemma fmExp_nonneg (A : Matrix V V ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    ∀ i j, 0 ≤ matExp A i j := by
  have hp : ∀ n : ℕ, ∀ i j, 0 ≤ (A ^ n) i j := by
    intro n
    induction n with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split <;> norm_num
    | succ n ih =>
      rw [pow_succ]
      exact fmMul_nonneg _ _ ih hA
  intro i j
  rw [← (fmEntry_hasSum A i j).tsum_eq]
  apply tsum_nonneg
  intro n
  exact mul_nonneg (by positivity) (hp n i j)

private lemma fmExp_scalar_off (c : ℝ) (x y : V) (hxy : x ≠ y) :
    matExp (c • (1 : Matrix V V ℝ)) x y = 0 := by
  have hp : ∀ n : ℕ, ((c • (1 : Matrix V V ℝ)) ^ n) x y = 0 := by
    intro n
    induction n with
    | zero => simp [Matrix.one_apply, hxy]
    | succ n ih =>
      rw [pow_succ, mul_smul_comm, mul_one, Matrix.smul_apply, ih, smul_zero]
  rw [← (fmEntry_hasSum (c • (1 : Matrix V V ℝ)) x y).tsum_eq]
  simp [hp]

private lemma fmExp_scalar_nonneg (c : ℝ) :
    ∀ x y : V, 0 ≤ matExp (c • (1 : Matrix V V ℝ)) x y := by
  intro x y
  by_cases hxy : x = y
  · subst y
    rw [show c = c / 2 + c / 2 by ring, matExp_smul_add, Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro z _
    by_cases hxz : x = z
    · subst z
      exact mul_self_nonneg _
    · simp [fmExp_scalar_off (c / 2) x z hxz]
  · exact le_of_eq (fmExp_scalar_off c x y hxy).symm

end

/-- Nonnegativity of `matExp (s • M)` for `s ≥ 0` when all off-diagonal entries of `M` are `≥ 0`
(via uniformization `M + λ I ≥ 0`). -/
theorem matExp_nonneg_of_offdiag {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hoff : ∀ x y, x ≠ y → 0 ≤ M x y) (s : ℝ) (hs : 0 ≤ s) :
    ∀ x y, 0 ≤ matExp (s • M) x y := by
  let A := s • M
  let c : ℝ := ∑ i, |A i i|
  let P := A + c • (1 : Matrix V V ℝ)
  have hP : ∀ i j, 0 ≤ P i j := by
    intro i j
    by_cases hij : i = j
    · subst j
      have hc : |A i i| ≤ c := by
        exact Finset.single_le_sum (f := fun k => |A k k|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ i)
      simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      linarith [neg_le_abs (A i i)]
    · simp only [P, A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        if_neg hij, smul_eq_mul, mul_zero, add_zero]
      exact mul_nonneg hs (hoff i j hij)
  have he : matExp A = matExp P * matExp ((-c) • (1 : Matrix V V ℝ)) := by
    have hsum : P + (-c) • (1 : Matrix V V ℝ) = A := by
      simp [P, neg_smul, add_assoc]
    calc
      matExp A = matExp (P + (-c) • (1 : Matrix V V ℝ)) := congrArg matExp hsum.symm
      _ = _ := fmExp_add_of_commute _ _ ((Commute.one_right P).smul_right (-c))
  change ∀ x y, 0 ≤ matExp A x y
  rw [he]
  exact fmMul_nonneg _ _ (fmExp_nonneg P hP) (fmExp_scalar_nonneg (-c))

section

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma fmEntry_cont (M : Matrix V V ℝ) (x y : V) :
    Continuous (fun t : ℝ => matExp (t • M) x y) := by
  exact continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_matExp_smul M t x y).1.continuousAt

private noncomputable def fmAct (M : Matrix V V ℝ) (x : V) (φ : V → ℝ) (t : ℝ) : ℝ :=
  ∑ y, matExp (t • M) x y * φ y

private lemma fmAct_zero (M : Matrix V V ℝ) (x : V) (φ : V → ℝ) :
    fmAct M x φ 0 = φ x := by
  simp [fmAct, matExp_zero, Matrix.one_apply, ite_mul]

private lemma fmAct_cont (M : Matrix V V ℝ) (x : V) (φ : V → ℝ) :
    Continuous (fmAct M x φ) := by
  unfold fmAct
  apply fmSum_cont
  intro y
  exact (fmEntry_cont M x y).mul continuous_const

private lemma fmAct_deriv (M : Matrix V V ℝ) (x : V) (φ : V → ℝ) (t : ℝ) :
    HasDerivAt (fmAct M x φ)
      (fmAct M x (fun z => ∑ y, M z y * φ y) t) t := by
  have he :
      fmAct M x (fun z => ∑ y, M z y * φ y) t =
        ∑ y, (matExp (t • M) * M) x y * φ y := by
    simp only [fmAct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [he]
  unfold fmAct
  apply fmSum_deriv
  intro y
  exact (hasDerivAt_matExp_smul M t x y).2.mul_const (φ y)

private lemma fmAntitone {f d : ℝ → ℝ}
    (hd : ∀ u, HasDerivAt f (d u) u)
    (hn : ∀ u, 0 ≤ u → d u ≤ 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    f t ≤ f s := by
  have ha : AntitoneOn f (Set.Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    · intro u _
      exact (hd u).continuousAt.continuousWithinAt
    · intro u _
      exact (hd u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hd u).deriv]
      exact hn u (interior_subset hu)
  exact ha hs (hs.trans hst) hst

private lemma fmFTC (f d : ℝ → ℝ) (hd : ∀ u, HasDerivAt f (d u) u)
    (hc : Continuous d) (s : ℝ) :
    (∫ u in (0 : ℝ)..s, d u) = f s - f 0 := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) (hc.intervalIntegrable _ _)

end

/-- Row sums of `matExp (s • M)` equal `1` when row sums of `M` equal `0`. -/
theorem matExp_row_sum_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hrow : ∀ x, ∑ y, M x y = 0) (s : ℝ) (x : V) :
    ∑ y, matExp (s • M) x y = 1 := by
  let φ : V → ℝ := fun _ => 1
  have hd : ∀ u, HasDerivAt (fmAct M x φ) 0 u := by
    intro u
    have h := fmAct_deriv M x φ u
    have he : (fun z => ∑ y, M z y * φ y) = (fun _ : V => (0 : ℝ)) := by
      funext z
      simp [φ, hrow]
    rw [he] at h
    simpa [fmAct] using h
  have h := fmFTC (fmAct M x φ) (fun _ => 0) hd continuous_const s
  rw [fmAct_zero] at h
  simp only [intervalIntegral.integral_zero, φ, fmAct, mul_one] at h
  linarith

/-- Row sums of `matExp (s • M)` are at most `1` for `s ≥ 0` when off-diagonal entries are `≥ 0`
and row sums are `≤ 0`. -/
theorem matExp_row_sum_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hoff : ∀ x y, x ≠ y → 0 ≤ M x y) (hrow : ∀ x, ∑ y, M x y ≤ 0)
    (s : ℝ) (hs : 0 ≤ s) (x : V) :
    ∑ y, matExp (s • M) x y ≤ 1 := by
  let φ : V → ℝ := fun _ => 1
  let ψ : V → ℝ := fun z => ∑ y, M z y * φ y
  have hn : ∀ u, 0 ≤ u → fmAct M x ψ u ≤ 0 := by
    intro u hu
    apply Finset.sum_nonpos
    intro z _
    apply mul_nonpos_of_nonneg_of_nonpos (matExp_nonneg_of_offdiag M hoff u hu x z)
    simpa [ψ, φ] using hrow z
  have h := fmAntitone (f := fmAct M x φ) (d := fmAct M x ψ)
    (fmAct_deriv M x φ) hn (s := 0) le_rfl hs
  rw [fmAct_zero] at h
  simpa [φ, fmAct] using h

/-- Detailed balance (reversibility): if `μ x * M x y = μ y * M y x`, then
`μ x * matExp (s • M) x y = μ y * matExp (s • M) y x`. -/
theorem matExp_reversible {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (μ : V → ℝ) (hrev : ∀ x y, μ x * M x y = μ y * M y x)
    (s : ℝ) (x y : V) :
    μ x * matExp (s • M) x y = μ y * matExp (s • M) y x := by
  let A := s • M
  have ha : ∀ i j, μ i * A i j = μ j * A j i := by
    intro i j
    simp only [A, Matrix.smul_apply, smul_eq_mul]
    calc
      μ i * (s * M i j) = s * (μ i * M i j) := by ring
      _ = s * (μ j * M j i) := by rw [hrev i j]
      _ = μ j * (s * M j i) := by ring
  have hp : ∀ n : ℕ, ∀ i j, μ i * (A ^ n) i j = μ j * (A ^ n) j i := by
    intro n
    induction n with
    | zero =>
      intro i j
      by_cases hij : i = j
      · subst j
        rfl
      · simp [Matrix.one_apply, hij, Ne.symm hij]
    | succ n ih =>
      intro i j
      conv_lhs => rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      conv_rhs => rw [pow_succ', Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      calc
        μ i * ((A ^ n) i k * A k j) =
            (μ i * (A ^ n) i k) * A k j := by ring
        _ = (μ k * (A ^ n) k i) * A k j := by rw [ih i k]
        _ = (μ k * A k j) * (A ^ n) k i := by ring
        _ = (μ j * A j k) * (A ^ n) k i := by rw [ha k j]
        _ = μ j * (A j k * (A ^ n) k i) := by ring
  have he :
      (fun n : ℕ => μ x * ((n.factorial : ℝ)⁻¹ * (A ^ n) x y)) =
      (fun n : ℕ => μ y * ((n.factorial : ℝ)⁻¹ * (A ^ n) y x)) := by
    funext n
    calc
      μ x * ((n.factorial : ℝ)⁻¹ * (A ^ n) x y) =
          (n.factorial : ℝ)⁻¹ * (μ x * (A ^ n) x y) := by ring
      _ = (n.factorial : ℝ)⁻¹ * (μ y * (A ^ n) y x) := by rw [hp n x y]
      _ = μ y * ((n.factorial : ℝ)⁻¹ * (A ^ n) y x) := by ring
  have hx := (fmEntry_hasSum A x y).mul_left (μ x)
  have hy := (fmEntry_hasSum A y x).mul_left (μ y)
  rw [he] at hx
  exact hx.unique hy

section

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma fmProduct_deriv (F G : ℝ → Matrix V V ℝ)
    (X Y : Matrix V V ℝ) (t : ℝ)
    (hF : ∀ i j, HasDerivAt (fun u => F u i j) (X i j) t)
    (hG : ∀ i j, HasDerivAt (fun u => G u i j) (Y i j) t)
    (x y : V) :
    HasDerivAt (fun u => (F u * G u) x y)
      ((X * G t + F t * Y) x y) t := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  apply fmSum_deriv
  intro z
  exact (hF x z).mul (hG z y)

private lemma fmProduct_cont (F G : ℝ → Matrix V V ℝ)
    (hF : ∀ i j, Continuous (fun u => F u i j))
    (hG : ∀ i j, Continuous (fun u => G u i j))
    (x y : V) :
    Continuous (fun u => (F u * G u) x y) := by
  simp only [Matrix.mul_apply]
  apply fmSum_cont
  intro z
  exact (hF x z).mul (hG z y)

end

/-- Duhamel perturbation formula for `matExp`. -/
theorem matExp_duhamel {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Matrix V V ℝ) (s : ℝ) (x y : V) :
    matExp (s • A) x y - matExp (s • B) x y =
      ∫ r in (0 : ℝ)..s, (matExp (r • B) * (A - B) * matExp ((s - r) • A)) x y := by
  let P := fun r : ℝ => matExp (r • B)
  let Q := fun r : ℝ => matExp ((s - r) • A)
  let g := fun r : ℝ => -((P r * Q r) x y)
  let d := fun r : ℝ => (P r * (A - B) * Q r) x y
  have hd : ∀ r, HasDerivAt g (d r) r := by
    intro r
    have hp : ∀ i j, HasDerivAt (fun u => P u i j) ((P r * B) i j) r :=
      fun i j => (hasDerivAt_matExp_smul B r i j).2
    have hq : ∀ i j, HasDerivAt (fun u => Q u i j) ((-(A * Q r)) i j) r := by
      intro i j
      have h := (hasDerivAt_matExp_smul A (s - r) i j).1.comp r
        ((hasDerivAt_id' r).const_sub s)
      simpa only [Q, Function.comp_def, Matrix.neg_apply, mul_neg_one, neg_one_mul] using h
    have h := (fmProduct_deriv P Q (P r * B) (-(A * Q r)) r hp hq x y).neg
    have he : P r * (A - B) * Q r =
        -((P r * B) * Q r + P r * (-(A * Q r))) := by
      rw [mul_sub, sub_mul, mul_neg, ← mul_assoc (P r) A (Q r)]
      abel
    change HasDerivAt (fun u => -((P u * Q u) x y))
      ((P r * (A - B) * Q r) x y) r
    rw [he, Matrix.neg_apply]
    exact h
  have hpcont : ∀ i j, Continuous (fun r => P r i j) := fmEntry_cont B
  have hqcont : ∀ i j, Continuous (fun r => Q r i j) := by
    intro i j
    exact (fmEntry_cont A i j).comp (continuous_const.sub continuous_id)
  have hc : Continuous d := by
    apply fmProduct_cont (fun r => P r * (A - B)) Q _ hqcont x y
    intro i j
    exact fmProduct_cont P (fun _ => A - B) hpcont
      (fun _ _ => continuous_const) i j
  have h := fmFTC g d hd hc s
  have hg0 : g 0 = -(matExp (s • A) x y) := by
    simp [g, P, Q, matExp_zero]
  have hgs : g s = -(matExp (s • B) x y) := by
    simp [g, P, Q, matExp_zero]
  rw [hg0, hgs] at h
  change matExp (s • A) x y - matExp (s • B) x y = ∫ r in (0 : ℝ)..s, d r
  rw [h]
  ring

/-- Monotone comparison: if `A, B` have nonnegative off-diagonals and `B ≤ A` entrywise, then
`matExp (s • B) ≤ matExp (s • A)` entrywise for `s ≥ 0`. -/
theorem matExp_le_of_entrywise_le {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Matrix V V ℝ) (hA : ∀ x y, x ≠ y → 0 ≤ A x y) (hB : ∀ x y, x ≠ y → 0 ≤ B x y)
    (hle : ∀ x y, B x y ≤ A x y) (s : ℝ) (hs : 0 ≤ s) (x y : V) :
    matExp (s • B) x y ≤ matExp (s • A) x y := by
  apply sub_nonneg.mp
  rw [matExp_duhamel A B s x y]
  apply intervalIntegral.integral_nonneg hs
  intro r hr
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hrs : 0 ≤ s - r := sub_nonneg.mpr hr.2
  have hdiff : ∀ i j, 0 ≤ (A - B) i j := by
    intro i j
    rw [Matrix.sub_apply]
    exact sub_nonneg.mpr (hle i j)
  exact fmMul_nonneg _ _
    (fmMul_nonneg _ _ (matExp_nonneg_of_offdiag B hB r hr0) hdiff)
    (matExp_nonneg_of_offdiag A hA (s - r) hrs) x y

section

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma fmQuadratic_nonpos (M : Matrix V V ℝ) (μ : V → ℝ)
    (hμ : ∀ i, 0 < μ i)
    (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hrow : ∀ i, ∑ j, M i j ≤ 0)
    (hrev : ∀ i j, μ i * M i j = μ j * M j i)
    (u : V → ℝ) :
    (∑ i, μ i * u i * (∑ j, M i j * u j)) ≤ 0 := by
  let a := fun i j => μ i * M i j * (u i) ^ 2
  have ha : (∑ i, ∑ j, a i j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    simp only [a, ← Finset.sum_mul, ← Finset.mul_sum]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hμ i).le (hrow i)) (sq_nonneg _)
  have hb : (∑ i, ∑ j, a j i) ≤ 0 := by
    rw [Finset.sum_comm]
    exact ha
  have hbound :
      2 * (∑ i, μ i * u i * (∑ j, M i j * u j)) ≤
        (∑ i, ∑ j, a i j) + (∑ i, ∑ j, a j i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    dsimp only [a]
    rw [← hrev i j]
    by_cases hij : i = j
    · subst j
      exact le_of_eq (by ring)
    · have hn := mul_nonneg
        (mul_nonneg (hμ i).le (hoff i j hij)) (sq_nonneg (u i - u j))
      nlinarith only [hn]
  linarith

private lemma fmNat_smul (n : ℕ) (M : Matrix V V ℝ) :
    n • M = (n : ℝ) • M := by
  ext i j
  simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]

private lemma fmDiag_deriv_nonpos (M : Matrix V V ℝ) (μ : V → ℝ)
    (hμ : ∀ i, 0 < μ i)
    (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hrow : ∀ i, ∑ j, M i j ≤ 0)
    (hrev : ∀ i j, μ i * M i j = μ j * M j i)
    (r : ℝ) (x : V) :
    (M * matExp (r • M)) x x ≤ 0 := by
  let P := matExp ((r / 2) • M)
  have hc : M * P = P * M := by
    ext i j
    exact (hasDerivAt_matExp_smul M (r / 2) i j).1.unique
      (hasDerivAt_matExp_smul M (r / 2) i j).2
  have he : matExp (r • M) = P * P := by
    unfold P
    rw [← matExp_smul_add, show r / 2 + r / 2 = r by ring]
  have hm : M * matExp (r • M) = P * (M * P) := by
    calc
      M * matExp (r • M) = (M * P) * P := by rw [he, mul_assoc]
      _ = (P * M) * P := congrArg (fun R => R * P) hc
      _ = P * (M * P) := mul_assoc _ _ _
  have hb : ∀ i, μ x * P x i = μ i * P i x :=
    fun i => matExp_reversible M μ hrev (r / 2) x i
  have hq := fmQuadratic_nonpos M μ hμ hoff hrow hrev (fun i => P i x)
  have hid :
      μ x * (P * (M * P)) x x =
        ∑ i, μ i * P i x * (∑ j, M i j * P j x) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, hb i, Matrix.mul_apply]
  rw [hm]
  have hn : μ x * (P * (M * P)) x x ≤ 0 := by
    rw [hid]
    exact hq
  by_contra! hp
  exact (not_lt_of_ge hn) (mul_pos (hμ x) hp)

end

/-- Diagonal symmetry/Cauchy–Schwarz identity and antitonicity for a `μ`-reversible sub-Markov
generator (`μ > 0`, off-diagonals `≥ 0`, row sums `≤ 0`). -/
theorem matExp_diag_sq_and_antitone {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (μ : V → ℝ) (hμ : ∀ x, 0 < μ x)
    (hoff : ∀ x y, x ≠ y → 0 ≤ M x y) (hrow : ∀ x, ∑ y, M x y ≤ 0)
    (hrev : ∀ x y, μ x * M x y = μ y * M y x) :
    (∀ t x, matExp ((2 * t) • M) x x / μ x =
      ∑ y, μ y * (matExp (t • M) x y / μ y) ^ 2) ∧
    (∀ s t, 0 ≤ s → s ≤ t → ∀ x, matExp (t • M) x x / μ x ≤ matExp (s • M) x x / μ x) := by
  constructor
  · intro t x
    rw [two_mul, fmNat_smul (t + t) M, Nat.cast_add, fmNat_smul t M,
      matExp_smul_add, Matrix.mul_apply, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    have hxy := matExp_reversible M μ hrev (t : ℝ) x y
    have hyx : matExp ((t : ℝ) • M) y x =
        μ x * matExp ((t : ℝ) • M) x y / μ y := by
      apply (eq_div_iff (hμ y).ne').mpr
      rw [mul_comm]
      exact hxy.symm
    rw [hyx]
    field_simp [(hμ x).ne', (hμ y).ne']
    <;> ring
  · intro s t hs hst x
    have hd : ∀ r : ℝ, HasDerivAt (fun u => matExp (u • M) x x)
        ((M * matExp (r • M)) x x) r :=
      fun r => (hasDerivAt_matExp_smul M r x x).1
    have hn : ∀ r : ℝ, 0 ≤ r → (M * matExp (r • M)) x x ≤ 0 :=
      fun r _ => fmDiag_deriv_nonpos M μ hμ hoff hrow hrev r x
    have hs' : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    have hmono := fmAntitone
      (f := fun u : ℝ => matExp (u • M) x x)
      (d := fun r : ℝ => (M * matExp (r • M)) x x)
      hd hn hs' hst'
    simpa only [fmNat_smul] using
      (div_le_div_of_nonneg_right hmono (hμ x).le)

/-- Spectral-gap decay from a positive superharmonic test function: if `M` is `μ`-reversible
sub-Markov (`μ > 0`, off-diag `≥ 0`, row sums `≤ 0`) and `h > 0` satisfies `(M *ᵥ h) x ≤ -α * h x`
with `α ≥ 0`, then `matExp (t • M) z z ≤ exp (-α * t)` for all `t ≥ 0` and `z`. -/
theorem matExp_diag_le_exp_of_superharmonic {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (μ h : V → ℝ) (α : ℝ)
    (hμ : ∀ x, 0 < μ x) (hoff : ∀ x y, x ≠ y → 0 ≤ M x y) (hrow : ∀ x, ∑ y, M x y ≤ 0)
    (hrev : ∀ x y, μ x * M x y = μ y * M y x)
    (hh : ∀ x, 0 < h x) (hα : 0 ≤ α)
    (hsup : ∀ x, ∑ y, M x y * h y ≤ -α * h x)
    (t : ℝ) (ht : 0 ≤ t) (z : V) :
    matExp (t • M) z z ≤ Real.exp (-α * t) := by
  let ψ := fun i => ∑ j, M i j * h j
  let F := fmAct M z h
  let D := fmAct M z ψ
  have hF : ∀ u, HasDerivAt F (D u) u := fmAct_deriv M z h
  have hD : ∀ u, 0 ≤ u → D u ≤ -α * F u := by
    intro u hu
    unfold D F fmAct
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      matExp (u • M) z i * ψ i ≤ matExp (u • M) z i * (-α * h i) :=
        mul_le_mul_of_nonneg_left (hsup i)
          (matExp_nonneg_of_offdiag M hoff u hu z i)
      _ = -α * (matExp (u • M) z i * h i) := by ring
  let G := fun u : ℝ => Real.exp (α * u) * F u
  let d := fun u : ℝ =>
    Real.exp (α * u) * α * F u + Real.exp (α * u) * D u
  have hd : ∀ u, HasDerivAt G (d u) u := by
    intro u
    have he : HasDerivAt (fun v : ℝ => Real.exp (α * v))
        (Real.exp (α * u) * α) u := by
      simpa using ((hasDerivAt_id' u).const_mul α).exp
    exact he.mul (hF u)
  have hn : ∀ u, 0 ≤ u → d u ≤ 0 := by
    intro u hu
    have ha : α * F u + D u ≤ 0 := by linarith [hD u hu]
    calc
      d u = Real.exp (α * u) * (α * F u + D u) := by
        unfold d
        ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ha
  have hGt := fmAntitone hd hn (s := 0) le_rfl ht
  have hG0 : G 0 = h z := by
    simp [G, F, fmAct_zero]
  rw [hG0] at hGt
  have hsingle : matExp (t • M) z z * h z ≤ F t := by
    exact Finset.single_le_sum (f := fun i => matExp (t • M) z i * h i)
      (fun i _ => mul_nonneg (matExp_nonneg_of_offdiag M hoff t ht z i) (hh i).le)
      (Finset.mem_univ z)
  have hbound :
      Real.exp (α * t) * (matExp (t • M) z z * h z) ≤
        Real.exp (α * t) * (Real.exp (-α * t) * h z) := by
    calc
      Real.exp (α * t) * (matExp (t • M) z z * h z) ≤
          Real.exp (α * t) * F t :=
        mul_le_mul_of_nonneg_left hsingle (Real.exp_pos _).le
      _ ≤ h z := hGt
      _ = Real.exp (α * t) * (Real.exp (-α * t) * h z) := by
        rw [← mul_assoc, ← Real.exp_add, show α * t + -α * t = 0 by ring,
          Real.exp_zero, one_mul]
  by_contra! hlt
  exact (not_lt_of_ge hbound)
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt (hh z)) (Real.exp_pos _))

/-- Superharmonic exit-probability bound (FTC form): if `M` has nonnegative off-diagonals on `V`,
`r ≥ 0`, and `φ ≥ 0` satisfies `(∑ y, M x y * φ y) + r x ≤ 0` for all `x`, then for all `t ≥ 0`
and `x`, `∫ u in 0..t, ∑ y, matExp (u • M) x y * r y ≤ φ x`. -/
theorem matExp_exit_integral_le_of_superharmonic {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (r φ : V → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ M x y)
    (hr : ∀ x, 0 ≤ r x) (hφ : ∀ x, 0 ≤ φ x)
    (hsup : ∀ x, (∑ y, M x y * φ y) + r x ≤ 0)
    (t : ℝ) (ht : 0 ≤ t) (x : V) :
    ∫ u in (0 : ℝ)..t, (∑ y, matExp (u • M) x y * r y) ≤ φ x := by
  let ψ := fun i => ∑ j, M i j * φ j
  have hd : ∀ u, HasDerivAt (fun v => -fmAct M x φ v) (-fmAct M x ψ u) u := by
    intro u
    exact (fmAct_deriv M x φ u).neg
  have hc : Continuous (fun u => -fmAct M x ψ u) := (fmAct_cont M x ψ).neg
  have hftc := fmFTC (fun v => -fmAct M x φ v) (fun u => -fmAct M x ψ u) hd hc t
  have hnonneg : 0 ≤ fmAct M x φ t := by
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (matExp_nonneg_of_offdiag M hoff t ht x i) (hφ i)
  change (∫ u in (0 : ℝ)..t, fmAct M x r u) ≤ φ x
  calc
    (∫ u in (0 : ℝ)..t, fmAct M x r u) ≤
        ∫ u in (0 : ℝ)..t, -fmAct M x ψ u := by
      apply intervalIntegral.integral_mono_on ht
        ((fmAct_cont M x r).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      intro u hu
      have hu0 : 0 ≤ u := by linarith [hu.1]
      unfold fmAct
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro i _
      have hi : r i ≤ -ψ i := by
        unfold ψ
        linarith [hsup i]
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left hi
        (matExp_nonneg_of_offdiag M hoff u hu0 x i)
    _ = -fmAct M x φ t - -fmAct M x φ 0 := hftc
    _ ≤ φ x := by
      rw [fmAct_zero]
      linarith

section

private lemma fmIntegral_sum {ι : Type*} [Fintype ι]
    (F : ι → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) (s : ℝ) :
    (∑ i, ∫ u in (0 : ℝ)..s, F i u) =
      ∫ u in (0 : ℝ)..s, ∑ i, F i u := by
  classical
  suffices ∀ a : Finset ι,
      (∑ i ∈ a, ∫ u in (0 : ℝ)..s, F i u) =
        ∫ u in (0 : ℝ)..s, ∑ i ∈ a, F i u from this Finset.univ
  intro a
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih =>
    have hc : Continuous (fun u => ∑ j ∈ a, F j u) := by
      apply continuous_finsetSum
      intro j _
      exact hF j
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add ((hF i).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), ih]

end

/-- **Lemma 4.5 (`lem:kill`) — Killing at one vertex:**
For any finite weighted multigraph `(G, w)` with `N = Fintype.card V > 0` vertices, nonnegative
edge weights `w`, vertex `u`, and time `s > 0`:
1. For every vertex `vStar` and all `x, y`, `killedHeatKernel G w vStar s x y ≤ graphHeatKernel G w s x y`.
2. There exists a vertex `vStar` such that
   `killedHeatKernel G w vStar s u u ≥ (1 - s / N) * graphHeatKernel G w s u u`. -/
theorem lem_kill {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : FiniteMultiGraph V) (w : G.Edge → ℝ) (hw : ∀ e, 0 ≤ w e)
    (u : V) (s : ℝ) (hs : 0 < s) :
    (∀ vStar x y, killedHeatKernel G w vStar s x y ≤ graphHeatKernel G w s x y) ∧
    ∃ vStar : V,
      (1 - s / (Fintype.card V : ℝ)) * graphHeatKernel G w s u u ≤
        killedHeatKernel G w vStar s u u := by
  let A := graphGenerator G w
  let K := fun v : V => killedGenerator G w v
  have hA : ∀ i j, i ≠ j → 0 ≤ A i j := by
    intro i j hij
    simp only [A, graphGenerator, Matrix.of_apply, if_neg hij,
      FiniteMultiGraph.conductance]
    apply Finset.sum_nonneg
    intro e _
    split
    · exact hw e
    · exact le_rfl
  have hK : ∀ v i j, i ≠ j → 0 ≤ K v i j := by
    intro v i j hij
    have hn : ¬(i = v ∧ j = v) := by
      rintro ⟨hi, hj⟩
      exact hij (hi.trans hj.symm)
    simpa only [K, killedGenerator, Matrix.of_apply, if_neg hn, sub_zero, A]
      using hA i j hij
  have hle : ∀ v i j, K v i j ≤ A i j := by
    intro v i j
    change graphGenerator G w i j - (if i = v ∧ j = v then 1 else 0) ≤
      graphGenerator G w i j
    apply sub_le_self
    split <;> norm_num
  have hcomp : ∀ v (t : ℝ), 0 ≤ t → ∀ i j,
      matExp (t • K v) i j ≤ matExp (t • A) i j := by
    intro v t ht i j
    exact matExp_le_of_entrywise_le A (K v) hA (hK v) (hle v) t ht i j
  constructor
  · intro v x y
    exact hcomp v s hs.le x y
  · let q := matExp (s • A) u u
    let loss := fun v : V => q - matExp (s • K v) u u
    let F := fun (v : V) (r : ℝ) =>
      matExp (r • A) u v * matExp ((s - r) • A) v u
    have hFc : ∀ v, Continuous (F v) := by
      intro v
      exact (fmEntry_cont A u v).mul
        ((fmEntry_cont A v u).comp (continuous_const.sub continuous_id))
    have hbound : ∀ v, loss v ≤ ∫ r in (0 : ℝ)..s, F v r := by
      intro v
      have hdiff : ∀ i j, (A - K v) i j =
          if i = v then (if j = v then (1 : ℝ) else 0) else 0 := by
        intro i j
        by_cases hi : i = v <;> by_cases hj : j = v <;>
          simp [A, K, killedGenerator, hi, hj]
      have hrank : ∀ P Q : Matrix V V ℝ,
          (P * (A - K v) * Q) u u = P u v * Q v u := by
        intro P Q
        simp only [Matrix.mul_apply, hdiff]
        simp [mul_ite, ite_mul]
      let f := fun r : ℝ =>
        matExp (r • K v) u v * matExp ((s - r) • A) v u
      have hfc : Continuous f :=
        (fmEntry_cont (K v) u v).mul
          ((fmEntry_cont A v u).comp (continuous_const.sub continuous_id))
      have hid : loss v = ∫ r in (0 : ℝ)..s, f r := by
        change matExp (s • A) u u - matExp (s • K v) u u = _
        rw [matExp_duhamel A (K v) s u u]
        simp only [hrank, f]
      rw [hid]
      apply intervalIntegral.integral_mono_on hs.le
        (hfc.intervalIntegrable _ _) ((hFc v).intervalIntegrable _ _)
      intro r hr
      have hr0 : 0 ≤ r := by linarith [hr.1]
      have hrs : 0 ≤ s - r := sub_nonneg.mpr hr.2
      exact mul_le_mul_of_nonneg_right (hcomp v r hr0 u v)
        (matExp_nonneg_of_offdiag A hA (s - r) hrs v u)
    have hsem : ∀ r : ℝ, ∑ v, F v r = q := by
      intro r
      unfold F q
      rw [← Matrix.mul_apply, ← matExp_smul_add, show r + (s - r) = s by ring]
    have hsum : (∑ v, loss v) ≤ s * q := by
      calc
        (∑ v, loss v) ≤ ∑ v, ∫ r in (0 : ℝ)..s, F v r :=
          Finset.sum_le_sum fun v _ => hbound v
        _ = ∫ r in (0 : ℝ)..s, ∑ v, F v r := fmIntegral_sum F hFc s
        _ = ∫ _r in (0 : ℝ)..s, q := by simp only [hsem]
        _ = s * q := by simp [intervalIntegral.integral_const, smul_eq_mul]
    obtain ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ loss Finset.univ_nonempty
    have hcard : (Fintype.card V : ℝ) * loss v ≤ s * q := by
      calc
        (Fintype.card V : ℝ) * loss v = ∑ _i : V, loss v := by
          simp [nsmul_eq_mul]
        _ ≤ ∑ i, loss i := Finset.sum_le_sum fun i hi => hv i hi
        _ ≤ s * q := hsum
    have hpos : 0 < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hdiv : loss v ≤ s / (Fintype.card V : ℝ) * q := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hpos).mpr
      rw [mul_comm (loss v)]
      exact hcard
    refine ⟨v, ?_⟩
    change (1 - s / (Fintype.card V : ℝ)) * q ≤ matExp (s • K v) u u
    unfold loss at hdiv
    linarith

end HeatKernelQI

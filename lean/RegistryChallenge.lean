-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Definitions for Heat Kernel Decay Is Not a Quasi-Isometry Invariant

All shared definitions used by the compared theorem statements in `HeatKernelQI.Paper.Statements`
and `RegistryChallenge` live in this single file:

1. **Section 4 (Finite graphs and island walks):** finite connected multigraphs `FiniteMultiGraph`,
   continuous-time transition kernel `graphHeatKernel` (via `matExp`), killed-at-one-vertex kernel
   `killedHeatKernel`, and the explicit island-chain construction (`IslandState`, `islandMass`,
   `islandKernel`, `islandSurvProb`).
2. **Section 7 (Infinite bounded-degree weighted trees and time change):** two-valued symmetric edge
   weights `IsEdgeWeightOn` (taking values in `{w₁, w₂}` on edges), bounded self-adjoint graph
   Laplacian `graphL2Generator` on `ℓ²(V)`, continuous-time heat kernel `graphL2HeatKernel`, and
   the time-change comparison setting.
3. **Sections 2–3 (Curved surfaces for Theorem 1.1):** the explicit sparse piece schedule `pieceKind`,
   hitting-probability and Green-function interfaces (`PointwiseHittingSystem`,
   `PointwiseDecaySystem`, `PointwiseSurfaceFamily`).
4. **Sections 5–6 (Curved surfaces for Theorem 1.2):** spectral-limit interface (`SurfaceLimitData`),
   inductive joining/localization interface (`SupSurfaceFamily`), and Saloff-Coste equivalence
   relations (`HeatKernelEquiv`, `HeatKernelEquivLarge`).
-/

@[expose] public section

open scoped BigOperators Topology

namespace HeatKernelQI

/-! ## 1. Finite Matrix Exponential and Finite Multigraph Walks (§4) -/

/-- Matrix exponential `exp(M)` for a real square matrix `M` on a finite type `V`, defined via
`NormedSpace.exp ℝ` on the finite-dimensional Banach algebra `(V → ℝ) →L[ℝ] (V → ℝ)`. -/
noncomputable def matExp {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    Matrix V V ℝ :=
  LinearMap.toMatrix' (NormedSpace.exp (Matrix.toLin' M).toContinuousLinearMap).toLinearMap

/-- A finite loopless undirected multigraph on vertex type `V`. -/
structure FiniteMultiGraph (V : Type*) [Fintype V] [DecidableEq V] where
  Edge : Type
  instFintypeEdge : Fintype Edge
  src : Edge → V
  dst : Edge → V
  loopless : ∀ e, src e ≠ dst e

attribute [instance] FiniteMultiGraph.instFintypeEdge

/-- Underlying simple graph of a finite multigraph (adjacent iff joined by at least one edge). -/
def FiniteMultiGraph.toSimpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteMultiGraph V) : SimpleGraph V where
  Adj x y := ∃ e : G.Edge, (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨e, h1 | h2⟩
    · exact ⟨e, Or.inr h1⟩
    · exact ⟨e, Or.inl h2⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact G.loopless e (h1.trans h2.symm)
    · exact G.loopless e (h1.trans h2.symm)⟩

/-- Total edge conductance between distinct vertices `x` and `y` in a weighted finite multigraph. -/
def FiniteMultiGraph.conductance {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteMultiGraph V) (w : G.Edge → ℝ) (x y : V) : ℝ :=
  if x = y then 0
  else ∑ e : G.Edge,
    if (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x) then w e else 0

/-- Generator matrix `L` of the continuous-time walk that crosses each edge `e` at rate `w e`. -/
def graphGenerator {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteMultiGraph V) (w : G.Edge → ℝ) : Matrix V V ℝ :=
  Matrix.of fun x y =>
    if x = y then -(∑ z : V, G.conductance w x z) else G.conductance w x y

/-- Continuous-time transition function `q_s(u, v) = (exp(s L))_{u, v}` of the walk on `(G, w)`. -/
noncomputable def graphHeatKernel {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteMultiGraph V) (w : G.Edge → ℝ) (s : ℝ) (u v : V) : ℝ :=
  matExp (s • graphGenerator G w) u v

/-- Generator matrix `L^†` of the walk additionally killed at rate `1` while at vertex `vStar`. -/
def killedGenerator {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteMultiGraph V) (w : G.Edge → ℝ) (vStar : V) : Matrix V V ℝ :=
  Matrix.of fun x y => graphGenerator G w x y - if x = vStar ∧ y = vStar then 1 else 0

/-- Transition function `q^†_s(u, v)` of the walk on `(G, w)` killed at rate `1` at `vStar`. -/
noncomputable def killedHeatKernel {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteMultiGraph V) (w : G.Edge → ℝ) (vStar : V) (s : ℝ) (u v : V) : ℝ :=
  matExp (s • killedGenerator G w vStar) u v

/-- Dirichlet form `E^†(α, β) = ∑_e w_e (α_u - α_v)(β_u - β_v) + α_{vStar} β_{vStar}` of `q^†`. -/
def killedDirichletForm {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteMultiGraph V) (w : G.Edge → ℝ) (vStar : V) (α β : V → ℝ) : ℝ :=
  (∑ e : G.Edge, w e * (α (G.src e) - α (G.dst e)) * (β (G.src e) - β (G.dst e))) +
    α vStar * β vStar

/-! ### 1.1 Explicit Island Walk Construction (§4.1) -/

/-- Island length `k_i = n * 2^i` (for `1 ≤ i ≤ n`). -/
def islandK (n i : ℕ) : ℕ := n * 2 ^ i

/-- Island time scale `θ_i = 2^(n - i)`. -/
def islandTheta (n i : ℕ) : ℕ := 2 ^ (n - i)

/-- Common island time scale `t_* = n * 2^n`. -/
def islandTStar (n : ℕ) : ℕ := n * 2 ^ n

/-- Reverse recursion for `A_i`: `islandARev n d = A_{n - d}` with `A_n = 1` and
`A_{i-1} = n^2 * 32^{k_i} * A_i`. -/
def islandARev (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => n ^ 2 * 32 ^ (islandK n (n - d)) * islandARev n d

/-- Island multiplicity scale `A_i` for `1 ≤ i ≤ n`. -/
def islandA (n i : ℕ) : ℕ := islandARev n (n - i)

/-- Non-`ω` states `(i; k, l)` with `1 ≤ i ≤ n` (encoded as `i : Fin n` representing `i.1 + 1`),
`0 ≤ k ≤ k_{i+1}`, and `0 ≤ l ≤ k`. -/
abbrev IslandCell (n : ℕ) : Type :=
  Σ (i : Fin n) (k : Fin (islandK n (i.1 + 1) + 1)), Fin (k.1 + 1)

/-- Full state space of the island walk: the large state `ω` and all island cells `(i; k, l)`. -/
inductive IslandState (n : ℕ) : Type
  | omega : IslandState n
  | cell (c : IslandCell n) : IslandState n
  deriving DecidableEq

/-- `Fintype` instance on `IslandState n`. -/
instance instFintypeIslandState (n : ℕ) : Fintype (IslandState n) :=
  Fintype.ofEquiv (Unit ⊕ IslandCell n)
    { toFun := fun x => match x with | Sum.inl () => .omega | Sum.inr c => .cell c
      invFun := fun x => match x with | .omega => Sum.inl () | .cell c => Sum.inr c
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Origin state `o_i = (i; 0, 0)` of island `i` (`i : Fin n`, standing for `i.1 + 1`). -/
def islandOrigin (n : ℕ) (i : Fin n) : IslandState n :=
  IslandState.cell ⟨i, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩⟩

/-- Mass `μ(i; k, l) = θ_i * A_i * C(k, l) * 16^k` of a cell state. -/
def islandCellMass (n : ℕ) (c : IslandCell n) : ℕ :=
  islandTheta n (c.1.1 + 1) * islandA n (c.1.1 + 1) * Nat.choose c.2.1.1 c.2.2.1 * 16 ^ c.2.1.1

/-- Total mass `μ(I)` of the union of all islands. -/
def islandIMass (n : ℕ) : ℕ :=
  ∑ c : IslandCell n, islandCellMass n c

/-- Mass `μ(z)` of any state `z` (`μ(ω) = n * μ(I)`). -/
def islandMass (n : ℕ) : IslandState n → ℕ
  | .omega => n * islandIMass n
  | .cell c => islandCellMass n c

/-- Total mass `N = μ(I) + μ(ω) = (n + 1) * μ(I)`. -/
def islandTotalMass (n : ℕ) : ℕ :=
  (n + 1) * islandIMass n

/-- Whether an end `(i; k_i, l)` is good (`i = 1` or `l ≤ (7/12) k_i`). -/
def isGoodEnd (n : ℕ) (i : Fin n) (l : ℕ) : Bool :=
  decide (i.1 = 0 ∨ 12 * l ≤ 7 * islandK n (i.1 + 1))

/-- Directed forward conductance from cell `c` to state `z'` for weight 1 (`useSecond = false`)
or weight 2 (`useSecond = true`). -/
def islandFwdCond (n : ℕ) (useSecond : Bool) (c : IslandCell n) (z' : IslandState n) : ℝ :=
  let i := c.1
  let k := c.2.1.1
  let l := c.2.2.1
  let ki := islandK n (i.1 + 1)
  let base : ℝ := (islandA n (i.1 + 1) : ℝ) * (Nat.choose k l : ℝ) * (16 : ℝ) ^ k
  if hk : k < ki then
    let cLeft : IslandCell n := ⟨i, ⟨k + 1, Nat.succ_lt_succ hk⟩, ⟨l + 1, Nat.succ_lt_succ c.2.2.2⟩⟩
    let cRight : IslandCell n := ⟨i, ⟨k + 1, Nat.succ_lt_succ hk⟩, ⟨l, Nat.lt_succ_of_lt c.2.2.2⟩⟩
    let wRight : ℝ := if useSecond then 1 else 2
    (if z' = .cell cLeft then 2 * base else 0) +
      (if z' = .cell cRight then wRight * base else 0)
  else
    let target : IslandState n :=
      if isGoodEnd n i l then .omega
      else if _h0 : 0 < i.1 then islandOrigin n ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
      else .omega
    if z' = target then 4 * base else 0

/-- Symmetric total edge conductance `c(z, z')` between states `z ≠ z'` in the island walk. -/
def islandCond (n : ℕ) (useSecond : Bool) (z z' : IslandState n) : ℝ :=
  if z = z' then 0
  else
    (match z with | .omega => 0 | .cell c => islandFwdCond n useSecond c z') +
    (match z' with | .omega => 0 | .cell c' => islandFwdCond n useSecond c' z)

/-- Generator matrix `L̂` of the island walk `Ẑ` (reversible with respect to `μ`). -/
noncomputable def islandGenerator (n : ℕ) (useSecond : Bool) :
    Matrix (IslandState n) (IslandState n) ℝ :=
  Matrix.of fun z z' =>
    if z = z' then -(∑ y : IslandState n, islandCond n useSecond z y) / (islandMass n z : ℝ)
    else islandCond n useSecond z z' / (islandMass n z : ℝ)

/-- Symmetric kernel `p̂_t(z, z') = P_z(Ẑ_t = z') / μ(z')` of the island walk. -/
noncomputable def islandKernel (n : ℕ) (useSecond : Bool) (t : ℝ)
    (z z' : IslandState n) : ℝ :=
  matExp (t • islandGenerator n useSecond) z z' / (islandMass n z' : ℝ)

/-- Generator of the island walk killed upon hitting `ω` (restricted to `IslandCell n`). -/
noncomputable def islandKilledGenerator (n : ℕ) (useSecond : Bool) :
    Matrix (IslandCell n) (IslandCell n) ℝ :=
  Matrix.of fun c c' => islandGenerator n useSecond (.cell c) (.cell c')

/-- Survival probability `P_{o_n}(T_ω > t)` of the island walk starting at `o_n` before hitting `ω`,
computed as `∑_{c ∈ I} (exp(t L̂^I))_{o_n, c}`. -/
noncomputable def islandSurvProb (n : ℕ) (hn : 0 < n) (useSecond : Bool) (t : ℝ) : ℝ :=
  let onCell : IslandCell n := ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩⟩
  ∑ c : IslandCell n, matExp (t • islandKilledGenerator n useSecond) onCell c

/-! ## 2. Infinite Bounded-Degree Weighted Graphs and `ℓ²` Heat Kernel (§7) -/

/-- `w` is a symmetric edge weight on `G` taking values in `{w₁, w₂}` on edges and `0` off edges. -/
def IsEdgeWeightOn {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ) (w₁ w₂ : ℝ) : Prop :=
  (∀ u v, w u v = w v u) ∧
  (∀ u v, G.Adj u v → w u v = w₁ ∨ w u v = w₂) ∧
  (∀ u v, ¬ G.Adj u v → w u v = 0)

lemma graphL2_apply_memLp_and_bound {V : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (w : V → V → ℝ)
    (D : ℕ) (W : ℝ) (hW : 0 ≤ W)
    (hdeg : ∀ v, (G.neighborFinset v).card ≤ D)
    (hw : ∀ u v, |w u v| ≤ W)
    (f : lp (fun _ : V => ℝ) 2) :
    let g : V → ℝ := fun u => ∑ v ∈ G.neighborFinset u, w u v * (f v - f u)
    Memℓp g 2 ∧ ∀ s : Finset V, ∑ u ∈ s, (g u) ^ 2 ≤ (2 * (D : ℝ) * W) ^ 2 * ‖f‖ ^ 2 := by
  intro g
  have hpoint : ∀ u : V, (g u) ^ 2 ≤
      2 * (D : ℝ) * W ^ 2 * ((D : ℝ) * (f u) ^ 2 + ∑ v ∈ G.neighborFinset u, (f v) ^ 2) := by
    intro u
    have hcs : (∑ v ∈ G.neighborFinset u, w u v * (f v - f u)) ^ 2 ≤
        ((G.neighborFinset u).card : ℝ) *
          ∑ v ∈ G.neighborFinset u, (w u v * (f v - f u)) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hterm : ∑ v ∈ G.neighborFinset u, (w u v * (f v - f u)) ^ 2 ≤
        2 * W ^ 2 * ∑ v ∈ G.neighborFinset u, ((f v) ^ 2 + (f u) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      have hw2 : (w u v) ^ 2 ≤ W ^ 2 := by
        have h1 : |w u v| ≤ W := hw u v
        have h2 : 0 ≤ |w u v| := abs_nonneg (w u v)
        nlinarith [sq_abs (w u v)]
      have hdiff : (f v - f u) ^ 2 ≤ 2 * ((f v) ^ 2 + (f u) ^ 2) := by
        nlinarith [sq_nonneg (f v + f u)]
      have hmul : (w u v * (f v - f u)) ^ 2 = (w u v) ^ 2 * (f v - f u) ^ 2 := mul_pow _ _ _
      rw [hmul]
      calc (w u v) ^ 2 * (f v - f u) ^ 2
          ≤ W ^ 2 * (2 * ((f v) ^ 2 + (f u) ^ 2)) :=
            mul_le_mul hw2 hdiff (sq_nonneg _) (sq_nonneg _)
        _ = 2 * W ^ 2 * ((f v) ^ 2 + (f u) ^ 2) := by ring
    have hcard : ((G.neighborFinset u).card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdeg u
    have hsum_split : ∑ v ∈ G.neighborFinset u, ((f v) ^ 2 + (f u) ^ 2) ≤
        (D : ℝ) * (f u) ^ 2 + ∑ v ∈ G.neighborFinset u, (f v) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have : ((G.neighborFinset u).card : ℝ) * (f u) ^ 2 ≤ (D : ℝ) * (f u) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      linarith
    have hnn : 0 ≤ ∑ v ∈ G.neighborFinset u, (w u v * (f v - f u)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hstep1 : (g u) ^ 2 ≤ (D : ℝ) * ∑ v ∈ G.neighborFinset u, (w u v * (f v - f u)) ^ 2 :=
      le_trans hcs (mul_le_mul_of_nonneg_right hcard hnn)
    have hstep2 : (D : ℝ) * ∑ v ∈ G.neighborFinset u, (w u v * (f v - f u)) ^ 2 ≤
        (D : ℝ) * (2 * W ^ 2 * ∑ v ∈ G.neighborFinset u, ((f v) ^ 2 + (f u) ^ 2)) :=
      mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg D)
    have hstep3 : (D : ℝ) * (2 * W ^ 2 * ∑ v ∈ G.neighborFinset u, ((f v) ^ 2 + (f u) ^ 2)) ≤
        (D : ℝ) * (2 * W ^ 2 * ((D : ℝ) * (f u) ^ 2 + ∑ v ∈ G.neighborFinset u, (f v) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum_split (by positivity)) (Nat.cast_nonneg D)
    linarith [hstep1, hstep2, hstep3]
  have hf_sum : Summable (fun v : V => (f v) ^ 2) := by
    have h2 := lp.memℓp f
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h2
    have hEq : (fun v : V => (f v) ^ 2) = (fun v : V => ‖f v‖ ^ (2 : ENNReal).toReal) := by
      funext v
      rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [hEq]
    exact h2
  have hnorm_sq : ∑' v : V, (f v) ^ 2 = ‖f‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) f
    have h1 : ‖f‖ ^ (2 : ENNReal).toReal = ‖f‖ ^ 2 := by
      rw [ENNReal.toReal_ofNat, Real.rpow_two]
    have h2 : (fun v : V => ‖f v‖ ^ (2 : ENNReal).toReal) = (fun v : V => (f v) ^ 2) := by
      funext v
      rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [h1, h2] at h
    exact h.symm
  have hfin : ∀ s : Finset V, ∑ u ∈ s, (g u) ^ 2 ≤ (2 * (D : ℝ) * W) ^ 2 * ‖f‖ ^ 2 := by
    intro s
    classical
    let t : Finset V := s ∪ s.biUnion (fun u => G.neighborFinset u)
    have h1 : ∑ u ∈ s, (g u) ^ 2 ≤
        2 * (D : ℝ) * W ^ 2 *
          ((D : ℝ) * ∑ u ∈ s, (f u) ^ 2 + ∑ u ∈ s, ∑ v ∈ G.neighborFinset u, (f v) ^ 2) := by
      calc ∑ u ∈ s, (g u) ^ 2
          ≤ ∑ u ∈ s, 2 * (D : ℝ) * W ^ 2 *
              ((D : ℝ) * (f u) ^ 2 + ∑ v ∈ G.neighborFinset u, (f v) ^ 2) :=
            Finset.sum_le_sum fun u _ => hpoint u
        _ = 2 * (D : ℝ) * W ^ 2 *
              ∑ u ∈ s, ((D : ℝ) * (f u) ^ 2 + ∑ v ∈ G.neighborFinset u, (f v) ^ 2) := by
            rw [← Finset.mul_sum]
        _ = 2 * (D : ℝ) * W ^ 2 *
              ((D : ℝ) * ∑ u ∈ s, (f u) ^ 2 + ∑ u ∈ s, ∑ v ∈ G.neighborFinset u, (f v) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdouble : ∑ u ∈ s, ∑ v ∈ G.neighborFinset u, (f v) ^ 2 ≤
        (D : ℝ) * ∑ v ∈ t, (f v) ^ 2 := by
      have hswap : ∑ u ∈ s, ∑ v ∈ G.neighborFinset u, (f v) ^ 2 =
          ∑ v ∈ t, ∑ u ∈ s, if v ∈ G.neighborFinset u then (f v) ^ 2 else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u hu
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext v
        rw [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion]
        exact ⟨fun hv => ⟨Or.inr ⟨u, hu, hv⟩, hv⟩, fun h => h.2⟩
      rw [hswap, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hsub : s.filter (fun u => v ∈ G.neighborFinset u) ⊆ G.neighborFinset v := by
        intro u hu
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
        rw [SimpleGraph.mem_neighborFinset]
        exact G.symm.symm u v hu.2
      exact_mod_cast le_trans (Finset.card_le_card hsub) (hdeg v)
    have hs_le : ∑ u ∈ s, (f u) ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [← hnorm_sq]
      exact hf_sum.sum_le_tsum s (fun _ _ => sq_nonneg _)
    have ht_le : ∑ v ∈ t, (f v) ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [← hnorm_sq]
      exact hf_sum.sum_le_tsum t (fun _ _ => sq_nonneg _)
    have hcomb : (D : ℝ) * ∑ u ∈ s, (f u) ^ 2 + ∑ u ∈ s, ∑ v ∈ G.neighborFinset u, (f v) ^ 2 ≤
        2 * (D : ℝ) * ‖f‖ ^ 2 := by
      have hD : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      nlinarith
    calc ∑ u ∈ s, (g u) ^ 2
        ≤ 2 * (D : ℝ) * W ^ 2 * (2 * (D : ℝ) * ‖f‖ ^ 2) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hcomb (by positivity))
      _ = (2 * (D : ℝ) * W) ^ 2 * ‖f‖ ^ 2 := by ring
  refine ⟨?_, hfin⟩
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hsumm : Summable (fun u : V => (g u) ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin
  have hEq : (fun u : V => ‖g u‖ ^ (2 : ENNReal).toReal) = (fun u : V => (g u) ^ 2) := by
    funext u
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [hEq]
  exact hsumm

/-- Bounded self-adjoint graph Laplacian `L_w : ℓ²(V) →L[ℝ] ℓ²(V)` given by
`(L_w f)(u) = ∑_{v ~ u} w(u, v) (f(v) - f(u))` on a bounded-degree bounded-weight graph. -/
noncomputable def graphL2Generator {V : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (w : V → V → ℝ)
    (D : ℕ) (W : ℝ) (hW : 0 ≤ W)
    (hdeg : ∀ v, (G.neighborFinset v).card ≤ D)
    (hw : ∀ u v, |w u v| ≤ W) :
    lp (fun _ : V => ℝ) 2 →L[ℝ] lp (fun _ : V => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun u => ∑ v ∈ G.neighborFinset u, w u v * (f v - f u),
          (graphL2_apply_memLp_and_bound G w D W hW hdeg hw f).1⟩
      map_add' := fun f₁ f₂ => by
        ext u
        change (∑ v ∈ G.neighborFinset u, w u v * (f₁ v + f₂ v - (f₁ u + f₂ u))) =
          (∑ v ∈ G.neighborFinset u, w u v * (f₁ v - f₁ u)) +
            (∑ v ∈ G.neighborFinset u, w u v * (f₂ v - f₂ u))
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        ring
      map_smul' := fun c f => by
        ext u
        change (∑ v ∈ G.neighborFinset u, w u v * (c * f v - c * f u)) =
          c * (∑ v ∈ G.neighborFinset u, w u v * (f v - f u))
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring }
    (2 * (D : ℝ) * W)
    (fun f => by
      have hfin := (graphL2_apply_memLp_and_bound G w D W hW hdeg hw f).2
      let g : lp (fun _ : V => ℝ) 2 :=
        ⟨fun u => ∑ v ∈ G.neighborFinset u, w u v * (f v - f u),
          (graphL2_apply_memLp_and_bound G w D W hW hdeg hw f).1⟩
      change ‖g‖ ≤ 2 * (D : ℝ) * W * ‖f‖
      have hgnorm : ‖g‖ ^ 2 = ∑' u : V, (g u) ^ 2 := by
        have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) g
        have h1 : ‖g‖ ^ (2 : ENNReal).toReal = ‖g‖ ^ 2 := by
          rw [ENNReal.toReal_ofNat, Real.rpow_two]
        have h2 : (fun u : V => ‖g u‖ ^ (2 : ENNReal).toReal) = (fun u : V => (g u) ^ 2) := by
          funext u
          rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
        rw [h1, h2] at h
        exact h
      have htsum : ∑' u : V, (g u) ^ 2 ≤ (2 * (D : ℝ) * W) ^ 2 * ‖f‖ ^ 2 := by
        have hs : Summable (fun u : V => (g u) ^ 2) :=
          summable_of_sum_le (fun _ => sq_nonneg _) hfin
        exact hs.tsum_le_of_sum_le hfin
      have hsq : ‖g‖ ^ 2 ≤ (2 * (D : ℝ) * W * ‖f‖) ^ 2 := by
        rw [hgnorm]; calc ∑' u, (g u) ^ 2 ≤ (2 * (D : ℝ) * W) ^ 2 * ‖f‖ ^ 2 := htsum
          _ = (2 * (D : ℝ) * W * ‖f‖) ^ 2 := by ring
      have hnn : 0 ≤ 2 * (D : ℝ) * W * ‖f‖ := by positivity
      nlinarith [norm_nonneg g])

/-- Continuous-time heat kernel `p_s^w(u, v) = (exp(s L_w) δ_v)(u)` on a bounded-degree
bounded-weight graph `(G, w)`. -/
noncomputable def graphL2HeatKernel {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (w : V → V → ℝ)
    (D : ℕ) (W : ℝ) (hW : 0 ≤ W)
    (hdeg : ∀ v, (G.neighborFinset v).card ≤ D)
    (hw : ∀ u v, |w u v| ≤ W) (s : ℝ) (u v : V) : ℝ :=
  (NormedSpace.exp (s • graphL2Generator G w D W hW hdeg hw) (lp.single 2 v (1 : ℝ))) u

/-! ## 3. Curved-Surface Interfaces for Theorem 1.1 (§§2–3) -/

/-- Piece type along the infinite ray `M_θ` (§2.1): `P1`, `P2`, or `Q` (with trap). -/
inductive PieceKind : Type
  | P1 | P2 | Q
  deriving DecidableEq

/-- Exact sparse piece schedule of `M_θ` (§2.1): piece `k ≥ 1` is `Q` if `k = i^2` (`i ≥ 2`);
if `i^2 < k < (i+1)^2` (`i ≥ 1`), it is `P2` when `k - i^2 ≤ 2 θ i` and `P1` otherwise; piece `1`
is `P1`. -/
noncomputable def pieceKind (θ : ℝ) (k : ℕ) : PieceKind :=
  let i := Nat.sqrt k
  if k = 1 then .P1
  else if 2 ≤ i ∧ i * i = k then .Q
  else if ((k - i * i : ℕ) : ℝ) ≤ 2 * θ * (i : ℝ) then .P2
  else .P1

/-- Fekete rate `A_i = lim_{n → ∞} -(log F_i(n)) / n` for the homogeneous chain `M^(i)` (`eq:Ai`). -/
noncomputable def homDecayRate (Fhom : ℕ → ℝ) : ℝ :=
  ⨆ n : {m : ℕ // 1 ≤ m}, -(Real.log (Fhom n.1)) / (n.1 : ℝ)

/-- Green-function and hitting-probability interface for Lemma 2.2 (`lem:sym`). -/
structure HittingSymmetryData where
  F : ℕ → ℕ → ℝ
  G_1k : ℕ → ℝ
  G_k1 : ℕ → ℝ
  C_G : ℝ
  hCG_pos : 0 < C_G
  green_symm : ∀ k, 2 ≤ k → G_1k k = G_k1 k
  G_1k_lo : ∀ k, 2 ≤ k → C_G⁻¹ * F 1 k ≤ G_1k k
  G_1k_hi : ∀ k, 2 ≤ k → G_1k k ≤ C_G * F 1 k
  G_k1_lo : ∀ k, 2 ≤ k → C_G⁻¹ * F k 1 ≤ G_k1 k
  G_k1_hi : ∀ k, 2 ≤ k → G_k1 k ≤ C_G * F k 1

/-- Hitting-probability system on `M_θ` and the two homogeneous chains `M^(1), M^(2)` (§2.3).
Captures strong Markov multiplicativity `eq:mult`, Harnack `F ≤ H f`, collar step bounds `eq:eta`,
and locality of hitting `C_l` before `C_j` on pure blocks. -/
structure PointwiseHittingSystem (θ : ℝ) where
  F : ℕ → ℕ → ℝ
  f : ℕ → ℕ → ℝ
  fCirc : ℕ → ℕ → ℝ
  Fhom : Bool → ℕ → ℝ
  fhom : Bool → ℕ → ℝ
  Ublock : Bool → ℕ → ℝ
  H : ℝ
  η : ℝ
  hH_ge : 1 ≤ H
  hη_pos : 0 < η
  hη_lt : η < 1
  F_nonneg : ∀ j k, 0 ≤ F j k
  fCirc_le_F : ∀ j k, fCirc j k ≤ F j k
  fCirc_nonneg : ∀ j k, 0 ≤ fCirc j k
  -- Homogeneous chain sub/supermultiplicativity & Harnack
  Fhom_pos : ∀ b n, 1 ≤ n → 0 < Fhom b n
  fhom_pos : ∀ b n, 1 ≤ n → 0 < fhom b n
  fhom_le_Fhom : ∀ b n, 1 ≤ n → fhom b n ≤ Fhom b n
  Fhom_le_H : ∀ b n, 1 ≤ n → Fhom b n ≤ H * fhom b n
  Fhom_submult : ∀ b m n, 1 ≤ m → 1 ≤ n → Fhom b (m + n) ≤ Fhom b m * Fhom b n
  fhom_supermult : ∀ b m n, 1 ≤ m → 1 ≤ n → fhom b m * fhom b n ≤ fhom b (m + n)
  Fhom_one_le : ∀ b, Fhom b 1 ≤ 1 - η
  fhom_one_ge : ∀ b, η ≤ fhom b 1
  -- Multiplicativity (eq:mult) and one-step bounds (eq:eta) on M_θ
  F_mult_fwd : ∀ j k l, 1 ≤ j → j < k → k < l → F j l ≤ F j k * F k l
  fCirc_mult_fwd : ∀ j k l, 1 ≤ j → j < k → k < l → fCirc j k * fCirc k l ≤ fCirc j l
  F_mult_bwd : ∀ j k l, 1 ≤ j → j < k → k < l → F l j ≤ F l k * F k j
  fCirc_mult_bwd : ∀ j k l, 1 ≤ j → j < k → k < l → fCirc l k * fCirc k j ≤ fCirc l j
  fCirc_step_fwd : ∀ j, 1 ≤ j → η ≤ fCirc j (j + 1)
  fCirc_step_bwd : ∀ j, 1 ≤ j → η ≤ fCirc (j + 1) j
  F_step_fwd : ∀ j, 1 ≤ j → F j (j + 1) ≤ 1 - η
  F_step_bwd : ∀ j, 1 ≤ j → F (j + 1) j ≤ 1 - η
  -- Block locality (Lemma 2.3): U depends only on the block between C_j and C_l
  Ublock_nonneg : ∀ b d, 0 ≤ Ublock b d
  hom_lower_U : ∀ b d, 2 ≤ d → η * H⁻¹ * Ublock b d ≤ fhom b d
  hom_upper_U : ∀ b d, 2 ≤ d → Fhom b d ≤ Ublock b d / η
  block_lower_U : ∀ b j l, 1 ≤ j → j + 2 ≤ l →
    (∀ m, j ≤ m → m < l → pieceKind θ m = if b then .P2 else .P1) →
    η * H⁻¹ * Ublock b (l - j) ≤ fCirc j l
  block_upper_U : ∀ b j l, 1 ≤ j → j + 2 ≤ l →
    (∀ m, j ≤ m → m < l → pieceKind θ m = if b then .P2 else .P1) →
    F j l ≤ Ublock b (l - j) / η
  block_bwd_lower_U : ∀ b j l, 1 ≤ j → j + 2 ≤ l →
    (∀ m, j ≤ m → m < l → pieceKind θ m = if b then .P2 else .P1) →
    η * H⁻¹ * Ublock b (l - j) ≤ fCirc l j
  block_bwd_upper_U : ∀ b j l, 1 ≤ j → j + 2 ≤ l →
    (∀ m, j ≤ m → m < l → pieceKind θ m = if b then .P2 else .P1) →
    F l j ≤ Ublock b (l - j) / η
  -- Symmetry (from Lemma 2.2)
  sym_const : ℝ
  hsym_pos : 0 < sym_const
  F_sym_lo : ∀ k, 2 ≤ k → sym_const⁻¹ * F 1 k ≤ F k 1
  F_sym_hi : ∀ k, 2 ≤ k → F k 1 ≤ sym_const * F 1 k

/-- Decay system for Proposition 2.6 (`prop:decay`, §3) on a surface `M_θ` with trap base `Λ > 1`.
Bundles the hitting system together with the Riemannian parabolic Harnack, killed-semigroup,
trap excursion `eq:exc`, and Case 1 / Case 2 inequalities. -/
structure PointwiseDecaySystem (θ Λ : ℝ) where
  hθ0 : 0 ≤ θ
  hθ1 : θ ≤ 1
  hΛ : 1 < Λ
  hit : PointwiseHittingSystem θ
  Point : Type
  p : ℝ → Point → ℝ
  q : ℝ → ℝ
  p_pos : ∀ t x, 0 < t → 0 < p t x
  q_pos : ∀ t, 0 < t → 0 < q t
  q_antitone : ∀ s t, 0 < s → s ≤ t → q t ≤ q s
  -- Parabolic Harnack comparison between p(t, x, x) and q(t)
  harnack : ∀ x : Point, ∃ Cx T0 : ℝ, 0 < Cx ∧ 0 < T0 ∧
    ∀ t, T0 ≤ t → Cx⁻¹ * q (t + Cx) ≤ p t x ∧ p t x ≤ Cx * q (t - Cx)
  -- §3.1 Lower bound interface (hitting C_k before t/8, excursion [t, 3t/2], returning to D)
  c_lo : ℝ
  C_lo : ℝ
  c_exp_lo : ℝ
  T_lo : ℝ
  hc_lo : 0 < c_lo
  hC_lo : 0 < C_lo
  hc_exp_lo : 0 < c_exp_lo
  hT_lo : 1 ≤ T_lo
  q_lower_step : ∀ t : ℝ, T_lo ≤ t → ∀ i : ℕ, 2 ≤ i →
    t ≤ (Λ ^ (i * i)) ^ 2 →
    let k := i * i
    let p_go := c_lo * hit.fCirc 1 k - C_lo * Real.exp (-c_exp_lo * t)
    let p_back := c_lo * hit.fCirc k 1 - C_lo * Real.exp (-c_exp_lo * t)
    0 ≤ p_go → 0 ≤ p_back →
    c_lo * t⁻¹ * (t ^ (-(1 : ℝ) / 2)) * p_go * p_back ≤ q t
  -- §3.2 Upper bound interface (eq:q + Case 1 trace semigroup + Case 2 excursions in large traps)
  C_up : ℝ
  c_up : ℝ
  δ : ℝ
  T_up : ℝ
  hC_up : 0 < C_up
  hc_up : 0 < c_up
  hδ_pos : 0 < δ
  hδ_lt : δ < 1
  hT_up : Real.exp 2 ≤ T_up
  q_upper_split : ∀ t : ℝ, T_up ≤ t → ∀ n : ℕ, 1 ≤ n →
    let L := Real.sqrt t / Real.log t
    q t ≤ (C_up / t) *
      (C_up * L ^ 2 * Real.exp (-c_up * t / L ^ 2) +
       (1 - δ) ^ n +
       C_up * Real.sqrt ((4 * (n : ℝ)) / t) *
         ∑' i : ℕ, if 2 ≤ i ∧ L < Λ ^ (i * i)
           then hit.F 1 (i * i) * hit.F (i * i) 1 else 0)

/-- Full geometric family for Theorem 1.1 (`thm:point`, §1 & §2.4): for every funnel cylinder length
`ℓ > 0`, trap base `Λ > 1`, and mixing parameter `θ ∈ [0, 1]`, provides the glued surface `M` with
comparable complete bounded-geometry metrics `g_θ` whose heat kernels satisfy
`PointwiseDecaySystem θ Λ`, plus the recurrence consequence of Lemma 2.5 (`lem:small`). -/
structure PointwiseSurfaceFamily where
  Surface : Type
  Metric : Type
  isConnectedCompleteBoundedGeom : Surface → Metric → Prop
  comparableMetrics : Surface → Metric → Metric → ℝ → Prop
  surfacePoint : Surface → Type
  surfacePoint_nonempty : ∀ M, Nonempty (surfacePoint M)
  diagHeatKernel : (M : Surface) → Metric → ℝ → surfacePoint M → ℝ
  -- Parameterized glued surfaces M_{θ, ℓ, Λ} share the same underlying surface for fixed (ℓ, Λ)
  carrier : (ℓ Λ : ℝ) → 0 < ℓ → 1 < Λ → Surface
  metricOf : (ℓ Λ θ : ℝ) → (hℓ : 0 < ℓ) → (hΛ : 1 < Λ) → 0 ≤ θ → θ ≤ 1 → Metric
  geom_ok : ∀ ℓ Λ θ hℓ hΛ h0 h1,
    isConnectedCompleteBoundedGeom (carrier ℓ Λ hℓ hΛ) (metricOf ℓ Λ θ hℓ hΛ h0 h1)
  metrics_comp : ∀ ℓ Λ θ₁ θ₂ hℓ hΛ h0₁ h1₁ h0₂ h1₂,
    ∃ C : ℝ, 0 < C ∧
      comparableMetrics (carrier ℓ Λ hℓ hΛ)
        (metricOf ℓ Λ θ₁ hℓ hΛ h0₁ h1₁) (metricOf ℓ Λ θ₂ hℓ hΛ h0₂ h1₂) C
  decaySystem : (ℓ Λ θ : ℝ) → (hℓ : 0 < ℓ) → (hΛ : 1 < Λ) → (h0 : 0 ≤ θ) → (h1 : θ ≤ 1) →
    PointwiseDecaySystem θ Λ
  -- Heat kernel of (carrier, metricOf) agrees with decaySystem.p
  pointEquiv : ∀ ℓ Λ θ hℓ hΛ h0 h1,
    (decaySystem ℓ Λ θ hℓ hΛ h0 h1).Point ≃ surfacePoint (carrier ℓ Λ hℓ hΛ)
  diagHeatKernel_eq : ∀ ℓ Λ θ hℓ hΛ h0 h1 t x,
    diagHeatKernel (carrier ℓ Λ hℓ hΛ) (metricOf ℓ Λ θ hℓ hΛ h0 h1) t x =
      (decaySystem ℓ Λ θ hℓ hΛ h0 h1).p t ((pointEquiv ℓ Λ θ hℓ hΛ h0 h1).symm x)
  -- A_2 is independent of ℓ and Λ; A_1(ℓ) depends on ℓ only and tends to 0 as ℓ → ∞ (via recurrence)
  Fhom2 : ℕ → ℝ
  fhom2 : ℕ → ℝ
  Fhom1 : ℝ → ℕ → ℝ
  fhom1 : ℝ → ℕ → ℝ
  hom2_eq : ∀ ℓ Λ θ hℓ hΛ h0 h1 n,
    (decaySystem ℓ Λ θ hℓ hΛ h0 h1).hit.Fhom true n = Fhom2 n ∧
    (decaySystem ℓ Λ θ hℓ hΛ h0 h1).hit.fhom true n = fhom2 n
  hom1_eq : ∀ ℓ Λ θ hℓ hΛ h0 h1 n,
    (decaySystem ℓ Λ θ hℓ hΛ h0 h1).hit.Fhom false n = Fhom1 ℓ n ∧
    (decaySystem ℓ Λ θ hℓ hΛ h0 h1).hit.fhom false n = fhom1 ℓ n
  -- Lemma 2.5 recurrence consequence: for every N ≥ 1 and ε ∈ (0, 1), ∃ L₀ > 0 such that
  -- ∀ ℓ ≥ L₀, f₁(N) ≥ 1 - ε
  recurrence_hit : ∀ (N : ℕ), 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → 1 - ε ≤ fhom1 ℓ N

/-! ## 4. Curved-Surface Interfaces for Theorem 1.2 (§§5–6) -/

/-- Saloff-Coste equivalence `φ ≈ ψ` (§1): `∃ 0 < c ≤ 1 ≤ C` with `c φ(C t) ≤ ψ(t) ≤ C φ(c t)`
for all `t ≥ 1`. -/
def HeatKernelEquiv (φ ψ : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ t : ℝ, 1 ≤ t → c * φ (C * t) ≤ ψ t ∧ ψ t ≤ C * φ (c * t)

/-- Weaker large-time Saloff-Coste equivalence (Definition 1.2 of [SC]): same bounds for `t ≥ T₀`. -/
def HeatKernelEquivLarge (φ ψ : ℝ → ℝ) : Prop :=
  ∃ c C T₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ t : ℝ, T₀ ≤ t → c * φ (C * t) ≤ ψ t ∧ ψ t ≤ C * φ (c * t)

/-- Spectral and pointed-limit data for a sequence of glued surfaces `X_m` over a fixed finite
weighted graph `(Γ, w, vStar)`. Encapsulates Steps 1–3 of Proposition 5.1 (§5.1, backed by
Sarnak–Xue covers `Σ_m` with `a_m → ∞`, `inj(Σ_m) → ∞`, `λ₁(Σ_m) ≥ c_* > 0`), assuming full-sequence
eigenfunction convergence to a single fixed eigenbasis `b` (`deep_tendsto`, `pointed_subseq`, i.e.
with Step 3's subsequence-of-every-subsequence reduction applied outside Lean when `E^†` has
repeated eigenvalues), together with the Step 4 heat-kernel spectral expansion (`spectral_eq`),
uniform exponential remainder bound (`rem_nonneg`, `rem_le`), spatial boundedness (`pX_bddAbove`),
and finite-graph spectral representation (`q_spectral`) of `q^†_σ`. -/
structure SurfaceLimitData {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteMultiGraph V) (w : G.Edge → ℝ) (vStar : V) where
  N : ℕ
  hN : N = Fintype.card V
  κ : ℝ
  hκ : 0 < κ
  a : ℕ → ℝ
  ha_pos : ∀ m, 0 < a m
  ha_top : Filter.Tendsto a Filter.atTop Filter.atTop
  X : ℕ → Type
  hX_ne : ∀ m, Nonempty (X m)
  pX : (m : ℕ) → ℝ → X m → ℝ
  -- Spectral expansion on X_m with N small eigenvalues λ_j and normalized eigenfunctions ψ_j
  lam : ℕ → Fin N → ℝ
  psi : (m : ℕ) → Fin N → X m → ℝ
  rem : (m : ℕ) → ℝ → X m → ℝ
  c₁ : ℝ
  C_rem : ℝ
  hc₁ : 0 < c₁
  hC_rem : 0 ≤ C_rem
  spectral_eq : ∀ m τ (x : X m), 1 ≤ τ →
    a m * pX m τ x =
      (∑ j : Fin N, Real.exp (-(lam m j) * τ) * (psi m j x) ^ 2) + a m * rem m τ x
  rem_nonneg : ∀ m τ (x : X m), 1 ≤ τ → 0 ≤ rem m τ x
  rem_le : ∀ m τ (x : X m), 1 ≤ τ → rem m τ x ≤ C_rem * Real.exp (-c₁ * τ)
  pX_bddAbove : ∀ m τ, 1 ≤ τ → BddAbove (Set.range (pX m τ))
  -- Limiting spectral representation of q^† via orthonormal eigenbasis b_j with eigenvalues ν_j
  nu : Fin N → ℝ
  b : Fin N → V → ℝ
  q_spectral : ∀ (σ : ℝ) (ξ : V → ℝ), 0 < σ →
    ∑ j : Fin N, Real.exp (-(nu j) * σ) * (∑ v : V, b j v * ξ v) ^ 2 =
      ∑ u : V, ∑ v : V, ξ u * killedHeatKernel G w vStar σ u v * ξ v
  lam_tendsto : ∀ j : Fin N, Filter.Tendsto (fun m => a m * lam m j) Filter.atTop (𝓝 (κ * nu j))
  -- Pointed-limit compactness (Step 3): any sequence x_k ∈ X_{ψ k} along any strictly increasing
  -- subsequence ψ has a further subsequence with ψ_j(x_{φ k}) → b_j · ξ where ξ ≥ 0, ∑_v ξ_v ≤ 1
  pointed_subseq : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ (x : ∀ k, X (ψ k)),
    ∃ (φ : ℕ → ℕ) (ξ : V → ℝ),
      StrictMono φ ∧
      (∀ v, 0 ≤ ξ v) ∧
      (∑ v : V, ξ v ≤ 1) ∧
      ∀ j : Fin N, Filter.Tendsto
        (fun k => psi (ψ (φ k)) j (x (φ k)))
        Filter.atTop (𝓝 (∑ v : V, b j v * ξ v))
  -- Deep points in Σ^u give ξ = δ_u
  deepPoint : (u : V) → (m : ℕ) → X m
  deep_tendsto : ∀ (u : V) (j : Fin N),
    Filter.Tendsto (fun m => psi m j (deepPoint u m)) Filter.atTop (𝓝 (b j u))

/-- Inductive surface-joining and localization interface for Theorem 1.2 (§6).
Given any sequence of finite weighted multigraphs `(Γ_i, w_i^(1), w_i^(2), vStar_i)` and target
times `s_i > 0`, produces the joined connected surface `M` with two comparable complete
bounded-geometry metrics `g_1, g_2`, areas `a_i`, and heat-kernel suprema `Φ_1, Φ_2` satisfying
Proposition 5.1 (`prop:limit`), exponential decay on `ℍ², W_{ℓ_1}, W_{ℓ_2}`, and ball-isometry
localization (`eq:Ui`, `eq:exp`, `eq:sep`). -/
structure SupSurfaceFamily where
  Surface : Type
  Metric : Type
  isConnectedCompleteBoundedGeom : Surface → Metric → Prop
  comparableMetrics : Surface → Metric → Metric → ℝ → Prop
  supHeatKernel : Surface → Metric → ℝ → ℝ
  -- Exponential decay constants on ℍ², W_{ℓ₁}, W_{ℓ₂}
  c_hyp : ℝ
  C_hyp : ℝ
  hc_hyp : 0 < c_hyp
  hC_hyp : 0 < C_hyp
  κ : ℝ
  hκ : 0 < κ
  -- Given a sequence of finite graph steps (with chosen u_i, vStar_i, s_i) and a single positive
  -- accuracy scale C₀ (setting eps_i = C₀ / (a_i * N_i)), build the joined surface M with two
  -- comparable metrics g_1, g_2 whose heat-kernel suprema supHeatKernel M g_1, supHeatKernel M g_2
  -- satisfy Proposition 5.1, exponential decay, and localization
  joinFromGraphs :
    ∀ (V : ℕ → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
      (G : ∀ i, FiniteMultiGraph (V i))
      (_hconn : ∀ i, (G i).toSimpleGraph.Connected)
      (w₁ w₂ : ∀ i, (G i).Edge → ℝ)
      (_hw₁ : ∀ i e, w₁ i e = 1 ∨ w₁ i e = 2)
      (_hw₂ : ∀ i e, w₂ i e = 1 ∨ w₂ i e = 2)
      (uStar vStar : ∀ i, V i)
      (s : ℕ → ℝ) (_hs : ∀ i, 0 < s i)
      (C₀ : ℝ) (_hC₀ : 0 < C₀),
      ∃ (M : Surface) (g₁ g₂ : Metric) (C : ℝ)
        (a : ℕ → ℝ) (p₁U p₂U : ℕ → ℝ → ℝ),
        0 < C ∧
        isConnectedCompleteBoundedGeom M g₁ ∧
        isConnectedCompleteBoundedGeom M g₂ ∧
        comparableMetrics M g₁ g₂ C ∧
        (∀ t, 0 < t → 0 < supHeatKernel M g₁ t) ∧
        (∀ s t, 0 < s → s ≤ t → supHeatKernel M g₁ t ≤ supHeatKernel M g₁ s) ∧
        (∀ i : ℕ, 1 ≤ i →
          0 < a i ∧
          let N_i : ℝ := (Fintype.card (V i) : ℝ)
          let t_i := a i * s i / κ
          let eps_i := C₀ / (a i * N_i)
          (i : ℝ) ≤ t_i ∧
          -- Proposition 5.1 applied at large enough m_i:
          (let q₁_max := Finset.univ.sup' Finset.univ_nonempty
             (fun v => killedHeatKernel (G i) (w₁ i) (vStar i) (s i / (i : ℝ)) v v)
           let q₂_val := killedHeatKernel (G i) (w₂ i) (vStar i) (s i) (uStar i) (uStar i)
           p₁U i (t_i / (i : ℝ)) ≤ q₁_max / a i + eps_i ∧
           q₂_val / a i - eps_i ≤ p₂U i t_i) ∧
          -- Exponential decay on ℍ², W_{ℓ₁}, W_{ℓ₂} (eq:exp):
          C_hyp * Real.exp (-c_hyp * (t_i / (i : ℝ))) ≤ eps_i ∧
          -- Localization (|p - p'| ≤ eps_i on M vs U_i^∞ / ℍ² / W_ℓ):
          supHeatKernel M g₁ (t_i / (i : ℝ)) ≤
            max (p₁U i (t_i / (i : ℝ))) (C_hyp * Real.exp (-c_hyp * (t_i / (i : ℝ)))) + eps_i ∧
          p₂U i t_i - eps_i ≤ supHeatKernel M g₂ t_i)

end HeatKernelQI

open scoped BigOperators Topology
open MeasureTheory Set

namespace HeatKernelQI.Paper

/-- **Theorem 1.1 (`thm:point`, §1):** Given `Fam : PointwiseSurfaceFamily` and `a, b > 3/2` (`ha`, `hb`),
proves pointwise heat-kernel decay exponents `-a` and `-b` for `Fam.diagHeatKernel M g₁`,
`Fam.diagHeatKernel M g₂` on `Nonempty (Fam.surfacePoint M)`. -/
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
  sorry

/-- **Theorem 1.2 (`thm:sup`, §1 & §6):** Given `Fam : SupSurfaceFamily`, combines unconditional
`prop_graphs` and `lem_kill` to prove positivity, antitonicity, and the unbounded supremum ratio
`Fam.supHeatKernel M g₂ t ≥ i * Fam.supHeatKernel M g₁ (t / i)` along `t ≥ i`. -/
theorem thm_sup (Fam : SupSurfaceFamily) :
    ∃ (M : Fam.Surface) (g₁ g₂ : Fam.Metric) (C : ℝ),
      0 < C ∧
      Fam.isConnectedCompleteBoundedGeom M g₁ ∧
      Fam.isConnectedCompleteBoundedGeom M g₂ ∧
      Fam.comparableMetrics M g₁ g₂ C ∧
      (∀ t, 0 < t → 0 < Fam.supHeatKernel M g₁ t) ∧
      (∀ s t, 0 < s → s ≤ t → Fam.supHeatKernel M g₁ t ≤ Fam.supHeatKernel M g₁ s) ∧
      (∀ i : ℕ, 1 ≤ i → ∃ t : ℝ, (i : ℝ) ≤ t ∧
        (i : ℝ) * Fam.supHeatKernel M g₁ (t / (i : ℝ)) ≤ Fam.supHeatKernel M g₂ t) := by
  sorry

/-- **§1 Corollary (L84–86, UNCONDITIONAL):** Given `hpos`, `hanti`, and `hratio`, proves
`¬ HeatKernelEquivLarge Φ₁ Φ₂ ∧ ¬ HeatKernelEquiv Φ₁ Φ₂` (including Saloff-Coste Definition 1.2). -/
theorem not_heatKernelEquivLarge_of_sup_ratio (Φ₁ Φ₂ : ℝ → ℝ)
    (hpos : ∀ t, 0 < t → 0 < Φ₁ t)
    (hanti : ∀ s t, 0 < s → s ≤ t → Φ₁ t ≤ Φ₁ s)
    (hratio : ∀ i : ℕ, 1 ≤ i → ∃ t : ℝ, (i : ℝ) ≤ t ∧ (i : ℝ) * Φ₁ (t / (i : ℝ)) ≤ Φ₂ t) :
    ¬ HeatKernelEquivLarge Φ₁ Φ₂ ∧ ¬ HeatKernelEquiv Φ₁ Φ₂ := by
  sorry

/-- **Lemma 2.1 (`lem:poin`, §2.2, 1D analytic core, UNCONDITIONAL):** For `C¹` `u` (`HasDerivAt`,
`ContinuousOn u'`), proves weighted Hardy–Poincaré on `[3, R]` (`3 ≤ R`, `u R = 0`) and Poincaré on `[0, ℓ]` (`1 ≤ ℓ`). -/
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
  sorry

/-- **Lemma 2.2 (`lem:sym`, §2.3):** Given `D : HittingSymmetryData`, proves hitting-probability
symmetry `C⁻¹ F(1, k) ≤ F(k, 1) ≤ C F(1, k)` for all `k ≥ 2`. -/
theorem lem_sym (D : HittingSymmetryData) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → C⁻¹ * D.F 1 k ≤ D.F k 1 ∧ D.F k 1 ≤ C * D.F 1 k := by
  sorry

/-- **Lemma 2.3 (`lem:block`, §2.3):** Given `θ : ℝ` and `S : PointwiseHittingSystem θ`, proves
Fekete decay rates `A_b > 0` and uniform pure-block hitting estimates for all pure blocks `[j, l)`. -/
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
  sorry

/-- **Lemma 2.4 (`lem:rate`, §2.3):** Given `0 ≤ θ ≤ 1` (`hθ0`, `hθ1`) and
`S : PointwiseHittingSystem θ`, proves the sparse block schedule hitting rate `exp(-A k + O(√k))`
for all `k ≥ 2`. -/
theorem lem_rate {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (S : PointwiseHittingSystem θ) :
    let A₁ := homDecayRate (S.Fhom false)
    let A₂ := homDecayRate (S.Fhom true)
    let A := (1 - θ) * A₁ + θ * A₂
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      Real.exp (-A * (k : ℝ) - C * Real.sqrt (k : ℝ)) ≤ S.fCirc 1 k ∧
      S.F 1 k ≤ Real.exp (-A * (k : ℝ) + C * Real.sqrt (k : ℝ)) ∧
      Real.exp (-A * (k : ℝ) - C * Real.sqrt (k : ℝ)) ≤ S.fCirc k 1 ∧
      S.F k 1 ≤ Real.exp (-A * (k : ℝ) + C * Real.sqrt (k : ℝ)) := by
  sorry

/-- **Lemma 2.5 (`lem:small`, §2.4):** Given `Fam : PointwiseSurfaceFamily` (which assumes
`A_2`'s `ℓ`-independence `hom2_eq`, `hom1_eq`, and `recurrence_hit`), proves `A_2 > 0` and
`A_1(ℓ) → 0` as `ℓ → ∞`. -/
theorem lem_small (Fam : PointwiseSurfaceFamily) :
    0 < homDecayRate Fam.Fhom2 ∧
    Filter.Tendsto (fun ℓ : ℝ => homDecayRate (Fam.Fhom1 ℓ)) Filter.atTop (𝓝 0) := by
  sorry

/-- **Proposition 2.6 (`prop:decay`, §2.4 & §3):** Given `θ Λ : ℝ`, `D : PointwiseDecaySystem θ Λ`,
and `x : D.Point`, proves pointwise decay exponent `-3/2 - A / log Λ` for `D.p t x` as `t → ∞`. -/
theorem prop_decay {θ Λ : ℝ} (D : PointwiseDecaySystem θ Λ) (x : D.Point) :
    let A₁ := homDecayRate (D.hit.Fhom false)
    let A₂ := homDecayRate (D.hit.Fhom true)
    let A := (1 - θ) * A₁ + θ * A₂
    Filter.Tendsto (fun t : ℝ => Real.log (D.p t x) / Real.log t)
      Filter.atTop (𝓝 (-(3 / 2 : ℝ) - A / Real.log Λ)) := by
  sorry

/-- **Proposition 4.1 (`prop:graphs`, §4, UNCONDITIONAL):** Finite connected multigraphs `Γ_n`
with weights in `{1, 2}` and sensitive heat kernel. -/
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
  sorry

/-- **Lemma 4.2 (`lem:mass`, §4.1, UNCONDITIONAL):** `N / μ(o_i) ≤ exp(C₁ k_i)`. -/
theorem lem_mass :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (i : Fin n),
        (islandTotalMass n : ℝ) / (islandMass n (islandOrigin n i) : ℝ) ≤
          Real.exp (C₁ * (islandK n (i.1 + 1) : ℝ)) := by
  sorry

/-- **Lemma 4.3 (`lem:fast`, §4.1, UNCONDITIONAL):** Fast mixing bound `p̂_t^(1)(z, z) ≤ C₂ / N`. -/
theorem lem_fast :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (z : IslandState n) (t : ℝ),
        C₂ * (islandTStar n : ℝ) ≤ t →
        islandKernel n false t z z ≤ C₂ / (islandTotalMass n : ℝ) := by
  sorry

/-- **Lemma 4.4 (`lem:slow`, §4.1, UNCONDITIONAL):** Slow exit `P_{o_n}^(2)(T_ω > (n-1)t_*/10) → 1`. -/
theorem lem_slow :
    Filter.Tendsto
      (fun n : ℕ =>
        if h : 2 ≤ n then
          islandSurvProb n (Nat.lt_of_lt_of_le Nat.two_pos h) true (((n : ℝ) - 1) * (islandTStar n : ℝ) / 10)
        else 0)
      Filter.atTop (𝓝 1) := by
  sorry

/-- **Lemma 4.5 (`lem:kill`, §4.3, UNCONDITIONAL):** Given any finite nonempty multigraph
`(G, w)` with nonnegative weights (`hw : ∀ e, 0 ≤ w e`), vertex `u`, and `s > 0`, killing at one
vertex `vStar` satisfies `q^† ≤ q` and `∃ vStar, (1 - s / |V|) q_s(u, u) ≤ q^†_s(u, u)`. -/
theorem lem_kill {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : FiniteMultiGraph V) (w : G.Edge → ℝ) (hw : ∀ e, 0 ≤ w e)
    (u : V) (s : ℝ) (hs : 0 < s) :
    (∀ vStar x y, killedHeatKernel G w vStar s x y ≤ graphHeatKernel G w s x y) ∧
    ∃ vStar : V,
      (1 - s / (Fintype.card V : ℝ)) * graphHeatKernel G w s u u ≤
        killedHeatKernel G w vStar s u u := by
  sorry

/-- **Proposition 5.1 (`prop:limit`, §5.1):** Given a finite nonempty multigraph `(G, w)` with
nonnegative weights (`hw : ∀ e, 0 ≤ w e`), `vStar : V`, `D : SurfaceLimitData G w vStar`, and
`0 < σ₀ < σ₁` (`hσ₀`, `hσ`), proves uniform and deep-point heat-kernel convergence on `X_m`. -/
theorem prop_limit {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : FiniteMultiGraph V) (w : G.Edge → ℝ) (hw : ∀ e, 0 ≤ w e) (vStar : V)
    (D : SurfaceLimitData G w vStar) (σ₀ σ₁ : ℝ) (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ₁) :
    (∀ u : V, ∀ σ ∈ Set.Icc σ₀ σ₁,
      Filter.Tendsto (fun m => D.a m * D.pX m (D.a m * σ / D.κ) (D.deepPoint u m))
        Filter.atTop (𝓝 (killedHeatKernel G w vStar σ u u))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in Filter.atTop,
      ∀ σ ∈ Set.Icc σ₀ σ₁,
        |D.a m * (⨆ x : D.X m, D.pX m (D.a m * σ / D.κ) x) -
          Finset.univ.sup' Finset.univ_nonempty (fun u => killedHeatKernel G w vStar σ u u)| < ε) := by
  sorry

/-- **Proposition 7.1 (`prop:tree`, §7, UNCONDITIONAL):** For every `ε > 0` (`hε`), constructs an
infinite countable tree `G` of degree `≤ 5` with two symmetric edge weights in `{1, 1 + ε}` and
exponentially separated `ℓ²` return probabilities. -/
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
  sorry

/-- **Lemma 7.2 (`lem:tc`, §7):** Given probability space `(Ω, μ)`, `0 < c ≤ C` (`hc`, `hC`),
`B` with `hB0`, bi-Lipschitz `hB_lip`, `hrel`, measurability (`hZ_meas`, `hZc_meas`), antitonicity
(`hZ_anti`, `hZc_anti`), and `s > 0` (`hs`), proves `P(Z_s = u) ≤ (2 C / c) P(Ž_{c s / 2} = u)`. -/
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
  sorry

/-- **§7 SRW Spectral Comparison (L538–541, UNCONDITIONAL):** For all `ξ : ℝ` with `|ξ| ≤ 1` (`hξ`)
and all `n : ℕ`, proves pointwise spectral bounds linking `P^{2n}(o, o)` to `H_r = exp(-r(I - P))`. -/
theorem srw_spectral_comparison (ξ : ℝ) (hξ : |ξ| ≤ 1) (n : ℕ) :
    ξ ^ (2 * n) ≤ Real.exp (-(2 * (n : ℝ)) * (1 - |ξ|)) ∧
    Real.exp (-(4 * (n : ℝ)) * (1 - ξ)) ≤ ξ ^ (2 * n) + Real.exp (-(2 * (n : ℝ))) := by
  sorry

end HeatKernelQI.Paper

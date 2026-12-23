import Quasigroup.CliffordMarginal
import Quasigroup.CutAggregate
import Quasigroup.JointSingleBase

/-! Apply the one-constituent hypothesis once in a primitive block. Its quantitative output is either one cheap discarded row, or the actual retained normal group with a constituent and both price bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

abbrev retained (Q : Problem.{u,v,w} p) (m : ℕ) :=
  residual m (⊤ : Subgroup Q.Marginal)

structure Live (Q : Problem.{u,v,w} p) (m : ℕ) : Prop where
  quasi : Quasi (retained Q m)
  constituent : Constituent (retained Q m)
  index : (retained Q m).index ≤ p^(5*Q.a)
  scalars : Nat.card (center (retained Q m)) < p^Q.a
  high : m < (center (retained Q m)).index

def Filtered (Q : Problem.{u,v,w} p) (m : ℕ) :=
  (retained Q m = ⊥ ∧ Q.imageSize ≤ m * p^(6*Q.a)) ∨ Live Q m

theorem from_anchor (A : Q.Anchor) (u : Constituent A.R) (low : p^(5*Q.a) ≤ m)
    (z : Nat.card (center A.R) < p^Q.a) : Filtered Q m := by
  have step := Peel.normal_step A.normal (A.small.trans low)
  by_cases large : m < (center A.R).index
  · have eq : retained Q m = A.R := step.same.symm.trans (quasi_block A.quasi large)
    right
    exact ⟨eq.symm ▸ A.quasi,eq.symm ▸ u,eq.symm ▸ A.small,eq.symm ▸ z,eq.symm ▸ large⟩
  left
  refine ⟨(step.join (small_block (le_of_not_gt large))).erases,?_⟩
  change Nat.card Q.Marginal ≤ _
  rw [←Cut.Block.multiply A.R,show 6*Q.a = Q.a+5*Q.a by omega,pow_add]
  exact Nat.mul_le_mul (le_of_not_gt large) (Nat.mul_le_mul z.le A.small)

theorem filtered (law : PrimitiveLaw.{u,v,w} p c) (a : 0 < Q.a) (h : Q.Irreducible)
    (r : Primitive Q) (low : p^((max 5 c)*Q.a) ≤ m) : Filtered Q m := by
  by_cases small : Q.imageSize ≤ m
  · have t : Peel m (⊤ : Subgroup Q.Marginal) ⊥ :=
      Peel.tiny (by rw [card_top]; exact small)
    exact Or.inl ⟨t.erases,small.trans (Nat.le_mul_of_pos_right _
      (Nat.pow_pos (Fact.out : p.Prime).pos))⟩
  have le (i : ℕ) (u : i ≤ max 5 c) : p^(i*Q.a) ≤ m :=
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_right Q.a u)).trans low
  obtain ⟨A,b⟩ := law Q a h r ((le c (le_max_right ..)).trans_lt (lt_of_not_ge small))
  haveI := A.normal
  exact from_anchor A b (le 5 (le_max_left ..)) (marginal_center a h r)

end QIso.Clifford


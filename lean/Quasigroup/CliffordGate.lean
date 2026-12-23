import Quasigroup.CliffordFamily

/-! Use the same numerical cutoff in every block. It dominates the permutation order and the primitive threshold but never needs to be compared to a classical order formula. -/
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

variable {W : Type v} [Group W] {I : Type t}

namespace Family
variable [Finite W] [Fintype I] (F : Family.{u,v,t} W I p)
  (vol : ∑ i, (F.Q i).a ≤ d)
  (room : needed c d ≤ l^2) (law : PrimitiveLaw.{u,v,v} p c)

include vol room

omit [Finite W] in
theorem permutation :
    F.act.ker.index ≤ p^(l^2) :=
  (F.fee vol).trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans room))

omit [Finite W] in
theorem local_bound (i : I) :
    p^(max 5 c * (F.Q i).a) ≤ p^(l^2) :=
  Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    ((Nat.mul_le_mul (le_max_right _ _) (F.dimension vol i)).trans room)

theorem gate (i : I) : Peel (p^(l^2)) ⊤ (F.each i).range :=
  Cut.boundary (F.inside i) (F.permutation vol room) (F.action i) (F.onto i)

include law

omit [Finite W] in
theorem filter (i : I) : Filtered (F.Q i) (p^(l^2)) :=
  filtered law (F.pos i) (F.irr i) (F.prim i) (F.local_bound vol room i)

def table (i : I) : Cut.Block.{v,v} F.act.ker (p^(l^2)) :=
  Clifford.row (F.filter vol room law i) (F.each i) (F.gate vol room i)

theorem separates : Separates (F.table vol room law) := F.separate

theorem table_paid (i : I) :
    Cut.Block.Paid p l 6 (F.Q i).a (F.table vol room law i) :=
  paid (F.filter vol room law i) (F.each i) (F.gate vol room i) le_rfl

theorem ready : ∃ J, Cut.Choice (Cut.read (F.table vol room law)) J :=
  read_choice _

theorem selected {J : Finset I} (e : Cut.Choice (Cut.read (F.table vol room law)) J)
    (j : J) : Live (F.Q j.val) (p^(l^2)) :=
  live_of_row (F.filter vol room law j) (F.each j) (F.gate vol room j)
    (Cut.nonzero _ _ e j)

end Family

end QIso.Clifford


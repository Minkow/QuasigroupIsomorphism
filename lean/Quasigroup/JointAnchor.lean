import Quasigroup.JointOrbitBound
import Quasigroup.JointAmbientDeleted

/-! The large-normal-subgroup hypothesis is separated from the
consequences of failure. No candidate list or index test is needed here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

structure Anchor where
  R : Subgroup Q.Marginal
  normal : R.Normal
  quasi : Quasi R
  small : R.index ≤ p^(5*Q.a)

namespace Anchor
variable {Q} (A : Q.Anchor) (b : Q.Base k) (f : Q.Fits m) (high : 20*m ≤ k)

def candidate : Q.Candidate where
  H := Q.preimage A.R
  size := by
    rw [preimage,index_comap_of_surjective _ (SmallSlot.action Q.G Q.X).rangeRestrict_surjective]
    exact A.small
  test := fun g => decide (Q.singleMap g ∈ A.R)
  ok := fun _ => decide_eq_true_iff

include f in
theorem price : A.R.index ≤ p^(5*m) :=
  A.small.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_left 5 f.1))

include b f high

theorem order : p^(k-5*m) < Nat.card A.R := by
  by_contra! h
  have t := Nat.mul_le_mul (A.price f) h
  rw [index_mul_card,← pow_add,Nat.add_sub_of_le (show 5*m ≤ k by omega)] at t
  exact b.big.not_ge t

theorem exceeds : p^Q.a < Nat.card A.R :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (show Q.a ≤ k-5*m by have := f.1; omega)) (A.order b f high)

theorem simple_action : ¬ Reducible (Q.preimage A.R) p Q.X :=
  NoSplit.normal_irreducible b.rigid b.irr A.normal A.quasi b.pos (A.exceeds b f high)

theorem center_size : Nat.card (center A.R) < p^Q.a :=
  center_bound_of_irreducible b.pos (A.simple_action b f high)

theorem quotient : p^(k-6*m) < (center A.R).index := by
  by_contra! h
  have z : Nat.card (center A.R) ≤ p^m := (A.center_size b f high).le.trans
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos f.1)
  have t := Nat.mul_le_mul h z
  rw [index_mul_card,← pow_add,show k-6*m+m = k-5*m by omega] at t
  exact (A.order b f high).not_ge t

theorem huge : p^(5*m)*p^(5*m) < (center A.R).index := by
  rw [← pow_add]
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (show 5*m+5*m ≤ k-6*m by omega)) (A.quotient b f high)

theorem not_deleted {I : Type i} [Fintype I] [Nonempty I]
    (F : Deleted.Space p I →ₗ[ZMod p] Q.X)
    (perm : Deleted.Model (Q.preimage A.R) F)
    (all : Deleted.Rich (Q.preimage A.R) F) : False :=
  b.excludes_deleted (C := A.candidate)
    ((Nat.mul_le_mul_left 20 f.1).trans high) (A.normal.comap Q.singleMap) perm all
end Anchor

end QIso.Tensor.Problem

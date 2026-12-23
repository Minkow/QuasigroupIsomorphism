import Quasigroup.JointAnchor
import Quasigroup.JointExhibit

/-! The remaining single-slot data involve only the normal group
and a small-index subgroup in natural coordinates. All size and failure
premises have already been derived from the ambient scan. -/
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

namespace Anchor
variable {Q} (A : Q.Anchor)

def NonDeleted : Prop :=
  ∀ (I : Type i) [Fintype I] [Nonempty I] (F : Deleted.Space p I →ₗ[ZMod p] Q.X),
    Deleted.Model (Q.preimage A.R) F → ¬ Deleted.Rich (Q.preimage A.R) F

structure Ready (m k : ℕ) : Prop where
  large : p^(k-5*m) < Nat.card A.R
  simple : ¬ Reducible (Q.preimage A.R) p Q.X
  center : Nat.card (Subgroup.center A.R) < p^Q.a
  quotient : p^(k-6*m) < (Subgroup.center A.R).index
  nonDeleted : NonDeleted.{u,v,w,v} A

theorem ready (b : Q.Base k) (f : Q.Fits m) (high : 20*m ≤ k) : A.Ready m k :=
  ⟨A.order b f high,A.simple_action b f high,A.center_size b f high,A.quotient b f high,
    fun _ _ _ F perm rich => A.not_deleted b f high F perm rich⟩

structure Natural (m c : ℕ) where
  U : Subgroup A.R
  bound : U.index ≤ p^(c*m)
  gens : Twins.Generators U
  data : Twins.Axis.{v,v} p U m
  slot : Twins.Slot data (Q.Marginal.subtype.comp (A.R.subtype.comp U.subtype))

def profile (b : Q.Base k) (f : Q.Fits m) (high : 20*m ≤ k)
    (cost : 1 ≤ c) (U : A.Natural m c) :
    Q.SideProfile m (p^(5*m)) (p^(c*m)) where
  R := A.R
  normal := A.normal
  quasi := A.quasi
  price := A.price f
  big := A.huge b f high
  small := (A.center_size b f high).le.trans
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (f.1.trans (Nat.le_mul_of_pos_left _ cost)))
  U := U.U
  bound := U.bound
  gen := U.gens
  data := U.data
  slot := U.slot

end Anchor

end QIso.Tensor.Problem

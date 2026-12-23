import Quasigroup.JointSpecial
import Quasigroup.JointNatural

/-! Counting the images of one extension-field basis avoids any order formula. Every available scalar field of a large irreducible normal group leaves at least fifteen coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

namespace Invariants
variable {K : Type v} [Field K] [Module K Q.X] (e : Over K R)

include e in
theorem order_bound : Nat.card R ≤ p^(Q.a * finrank K Q.X) := by
  letI : FiniteDimensional K Q.X := Module.Finite.of_finite
  let code := fun g : R => fun i => g.val.val (finBasis K Q.X i)
  have inj : Function.Injective code := by
    intro g h t
    have a : e.representation g = e.representation h := (finBasis K Q.X).ext (congrFun t)
    exact Subtype.ext (Subtype.ext (AddEquiv.ext (fun x => DFunLike.congr_fun a x)))
  have m := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K := ZMod p) (V := Q.X),
    show Nat.card (ZMod p) = p by rw [Nat.card_eq_fintype_card,ZMod.card],←pow_mul] at m

include e in
theorem enough (f : Q.Fits m) (high : 20*m ≤ k)
    (large : p^(k-5*m) < Nat.card R) : 15 ≤ finrank K Q.X := by
  by_contra! h
  have t : Q.a * finrank K Q.X ≤ m*14 := Nat.mul_le_mul f.1 (by omega)
  exact large.not_ge ((order_bound e).trans
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)))

variable {I : Type v} [Fintype I] [Finite K] [Module (ZMod p) K]

theorem half_eq (b : Q.X ≃ₗ[K] (I → K)) : Signed.halfRank p I K = Q.a := by
  let t := LinearEquiv.ofBijective (b.toLinearMap.toAddMonoidHom.toZModLinearMap p)
    b.bijective
  rw [←Signed.half_pi]
  exact t.finrank_eq.symm

end Invariants

end QIso.Tensor.Problem

import Quasigroup.CliffordField
import Quasigroup.CliffordNoAlt

/-! A faithful linear action on an embedded nonzero block consumes an entire exponent per basis vector. This estimate is valid even for a proper subfield of the endomorphism field. -/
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

variable {N : Subgroup Q.Marginal}

namespace Embedded
variable (E : Embedded N) {K : Type t} [Field K] [Module K E.U]

def Over (K : Type t) [Field K] [Module K E.U] : Prop :=
  ∀ g (c : K) u, E.act g (c • u) = c • E.act g u

variable (s : E.Over K)

def aut (s : E.Over K) : N →* (E.U ≃ₗ[K] E.U) where
  toFun g := { E.act g with map_smul' := s g }
  map_one' := LinearEquiv.ext fun x => by
    change E.act 1 x = x
    rw [map_one]; rfl
  map_mul' g h := LinearEquiv.ext fun x => by
    change E.act (g*h) x = E.act g (E.act h x)
    rw [map_mul]; rfl

include s in
theorem count (f : Function.Injective E.act) :
    Nat.card N ≤ p^(finrank (ZMod p) E.U * finrank K E.U) := by
  let code := fun g : N => fun j => E.act g (finBasis K E.U j)
  have inj : Function.Injective code := by
    intro g h eq
    have e : (E.aut s g).toLinearMap = (E.aut s h).toLinearMap :=
      (finBasis K E.U).ext (congrFun eq)
    exact f (AddEquiv.ext (fun x => DFunLike.congr_fun e x))
  have m := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_fun,Nat.card_fin,E.size,←pow_mul] at m

include s in
theorem high (f : Function.Injective E.act) {k : ℕ} (h : p^k < Nat.card N) :
    k < Q.a * finrank K E.U :=
  ((Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    (h.trans_le (E.count s f))).trans_le (Nat.mul_le_mul_right _ E.dimension)

end Embedded

end QIso.Clifford


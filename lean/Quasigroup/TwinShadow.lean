import Quasigroup.TwinCenters

/-! Construct the isomorphism of the simple quotients in a proper
subdirect pair. This step uses no recognition or lifting theorem. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {m n L k : ℕ}

namespace Pair
variable (T : Pair G A B)

variable (p : Quasi A) (q : Quasi B) (h : ¬ T.Full)

def graph : (A ⧸ center A) ≃* (B ⧸ center B) :=
  (QuotientGroup.quotientKerEquivOfSurjective (shadow T.x) (shadow_onto T.left)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (T.shadow_ker p q h)).trans
      (QuotientGroup.quotientKerEquivOfSurjective (shadow T.y) (shadow_onto T.right)))

theorem graph_eq (g : G) : T.graph p q h (shadow T.x g) = shadow T.y g := by
  let U := QuotientGroup.quotientKerEquivOfSurjective (shadow T.x) (shadow_onto T.left)
  have e : U.symm (shadow T.x g) = QuotientGroup.mk g := U.symm_apply_apply (QuotientGroup.mk g)
  unfold graph
  rw [MulEquiv.trans_apply,MulEquiv.trans_apply,e,QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

def Lifts (α : (A ⧸ center A) ≃* (B ⧸ center B)) (e : A ≃* B) :=
  ∀ a : A, α (QuotientGroup.mk a) = QuotientGroup.mk (e a)

def Aligned (e : A ≃* B) := ∀ g, (e (T.x g))⁻¹ * T.y g ∈ center B

theorem align {e : A ≃* B} (ok : Lifts (T.graph p q h) e) : T.Aligned e := by
  intro g
  apply QuotientGroup.eq.mp
  exact (ok (T.x g)).symm.trans (T.graph_eq p q h g)

end Pair

end QIso.Twins

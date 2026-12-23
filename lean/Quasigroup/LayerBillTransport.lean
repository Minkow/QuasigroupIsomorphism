import Quasigroup.LayerBillGuide

/-! Substitution of a prepared plan transports all admissible section queries together with their exact charges. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.LayerBill
open CallCost MatrixCost
open Gluing Tensor Gluing.Calls Short Adic
universe u v w
variable {G : Type u} [Group G] [Finite G] {I : Type u} [Finite I]
    {p a b c N t : ℕ} {σ : G →* Equiv.Perm I}
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
set_option maxHeartbeats 1890000
set_option synthInstance.maxHeartbeats 191000
set_option synthInstance.maxSize 10100


def transportPlan {q r : Adic.Prepared σ p a} (eq : q = r)
    (g : Guide r b) (fee : Read g c) {V : Type u} [AddCommGroup V] [DistribMulAction G V] [Finite V]
    (R : letI := perm σ (ZMod p); Section G (I → ZMod p) V) :
    letI := perm σ (ZMod p)
    let T := fun v : Adic.Prepared σ p a =>
      ∀ pass : ∀ s ∈ v.tests, wordAct V s [0,1,2] = 0, Audit (v.solve R pass) b
    ∀ pass, Detail (((congrArg T eq).mpr (fun h => g R h)) pass).read c := by
  subst r
  exact fee R

end QIso.LayerBill


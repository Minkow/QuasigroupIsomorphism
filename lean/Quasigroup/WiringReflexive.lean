import Quasigroup.WiringDual
import Quasigroup.ReflexiveSlot

/-! Convert a tuple of covectors of a dual position back into primal vectors. This preserves its length, independence and image bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
namespace Copies

open Thinning

variable (B : Axis.{u})

def reflexive : B.V ≃+ ((B.V →+ ZMod B.p) →+ ZMod B.p) :=
  BlockTest.bidual B.p B.V

theorem double (g : AddAut B.V) (x : B.V) :
    dualMap B.p (contragredient B g) (reflexive B x) = reflexive B (g x) := by
  apply AddMonoidHom.ext
  intro f
  obtain ⟨q,rfl⟩ := (contragredient B g).surjective f
  exact (Cluster.square (contragredient B g) (AddEquiv.refl (ZMod B.p))
      (reflexive B x) q).trans (evaluate B g x q).symm

theorem single (g : AddAut B.V) (y : ((B.V →+ ZMod B.p) →+ ZMod B.p)) :
    (reflexive B).symm (dualMap B.p (contragredient B g) y) = g ((reflexive B).symm y) := by
  obtain ⟨x,rfl⟩ := (reflexive B).surjective y
  rw [double,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]

theorem back {R : AddAut B.V → Prop}
    (h : Images B.p d η (dualRelated B.p (dualRelated B.p R))) : Images B.p d η R := by
  obtain ⟨c,x,L,a,b,y,v,_,ok⟩ := h
  let f := (reflexive B).symm
  refine Panel.independent (f ∘ x) (L.image (fun z => f ∘ z)) a b
    (Numbering.eval_move _ y) ((Nat.cast_le.mpr card_image_le).trans v) ?_
  intro g e
  refine mem_image.mpr ⟨dualMap B.p (contragredient B g) ∘ x,?_,?_⟩
  · exact ok _ ⟨_,⟨_,e,rfl⟩,rfl⟩
  exact funext fun i => single B g (x i)

end Copies
end QIso.Wiring


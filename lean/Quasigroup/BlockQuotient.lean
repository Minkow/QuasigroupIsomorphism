import Quasigroup.BlockLabels
import Mathlib.GroupTheory.Perm.Basic

/-! Each block moves by its direct image under the original
permutation. The action on classes can be trivial. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
variable [DecidableEq X] {S : List G} {D : Finset X} {R : Finset (X × X)}

structure Division (S : List G) (D : Finset X) (R : Finset (X × X)) : Prop
    extends Maximal S D R where
  inv : Invariant S D

open Equiv
namespace Division
variable (p : Division S D R)
include p

def point (g : groupOf S) (x : ↥D) : ↥D := ⟨g.val • x.val,p.inv _ g.property _ x.property⟩

theorem image_label (g : groupOf S) (x : ↥D) :
    (label R x).val.image (g.val • ·) = (label R (p.point g x)).val := by
  ext y
  rw [mem_image]
  constructor
  · rintro ⟨z,h,rfl⟩
    exact p.belongs.mpr (p.move _ g.property (p.belongs.mp h))
  intro h
  have t : (g.val • x.val,y) ∈ R := p.belongs.mp h
  have m := p.move _ ((groupOf S).inv_mem g.property) t
  rw [inv_smul_smul] at m
  exact ⟨_,p.belongs.mpr m,smul_inv_smul _ _⟩

def send (g : groupOf S) (B : Label D R) : Label D R :=
  ⟨B.val.image (g.val • ·),by
    obtain ⟨x,rfl⟩ := represented B
    rw [p.image_label]
    exact (label _ _).property⟩

theorem send_label (g : groupOf S) (x : ↥D) :
    p.send g (label R x) = label R (p.point g x) := Subtype.ext (p.image_label _ _)

theorem send_one (B : Label D R) : p.send 1 B = B := by
  obtain ⟨x,rfl⟩ := represented B
  rw [p.send_label]
  exact congrArg (label R) (Subtype.ext (one_smul G _))

theorem send_mul (g h : groupOf S) (B : Label D R) :
    p.send (g*h) B = p.send g (p.send h B) := by
  obtain ⟨x,rfl⟩ := represented B
  rw [p.send_label,p.send_label,p.send_label]
  exact congrArg (label R) (Subtype.ext (mul_smul g.val h.val _))

def action : groupOf S →* Perm (Label D R) where
  toFun g := {
    toFun := p.send g
    invFun := p.send g⁻¹
    left_inv := fun B => by rw [←p.send_mul,inv_mul_cancel,p.send_one]
    right_inv := fun B => by rw [←p.send_mul,mul_inv_cancel,p.send_one]
  }
  map_one' := Equiv.ext p.send_one
  map_mul' g h := Equiv.ext (p.send_mul g h)

theorem action_label (g : groupOf S) (x : ↥D) :
    p.action g (label R x) = label R (p.point g x) := p.send_label _ _

theorem same_size (g : groupOf S) (B : Label D R) :
    (p.action g B).val.card = B.val.card :=
  card_image_of_injective _ (MulAction.injective g.val)

theorem action_kernel (g : groupOf S) :
    g ∈ p.action.ker ↔ ∀ x ∈ D, (x,g.val • x) ∈ R := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h x hx
    apply (p.same ⟨x,hx⟩ (p.point g ⟨x,hx⟩)).mp
    rw [←p.action_label,h]
    rfl
  intro h
  apply Equiv.ext
  intro B
  obtain ⟨x,rfl⟩ := represented B
  rw [p.action_label]
  exact ((p.same x _).mpr (h _ x.property)).symm

end Division
end QIso.Soluble

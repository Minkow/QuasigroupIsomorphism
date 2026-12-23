import Quasigroup.OutlineNecessity

/-! Before the single-batch filters, the old point motion and the linear motion can be chosen independently. The name coordinate of the second group is redundant. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Outline
open Geometry Glue Finset Equiv
universe u v w t
variable {α β γ V W Y : Type u} [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
variable [Add V] [Add W] [Add Y] {A : Profile P V} {B : Profile Q W} {C : Profile R Y}
  {d : A.Names ≃ B.Names} {g : V ≃+ W}

structure Gate (X Z : Type u) where
  accepts : Set (X ≃ Z)
  close : ∀ ⦃p q r⦄, p ∈ accepts → q ∈ accepts → r ∈ accepts →
    ((p.trans q.symm).trans r) ∈ accepts

namespace Gate
variable {X Z : Type u} (D : Gate X Z) {x : X ≃ Z} (a : x ∈ D.accepts)

def slope (a : x ∈ D.accepts) : Subgroup (Perm X) where
  carrier := {p | p.trans x ∈ D.accepts}
  one_mem' := a
  mul_mem' := by
    intro p q hp hq
    have w : ((q.trans x).trans x.symm).trans (p.trans x) = (p*q).trans x := by
      ext
      simp
    change (p*q).trans x ∈ D.accepts
    rw [← w]
    exact D.close hq a hp
  inv_mem' := by
    intro p hp
    have w : (x.trans (p.trans x).symm).trans x = (p⁻¹).trans x := by
      ext
      simp
      rfl
    change (p⁻¹).trans x ∈ D.accepts
    rw [← w]
    exact D.close a hp a

theorem quotient {y : X ≃ Z} (t : y ∈ D.accepts) :
    y.trans x.symm ∈ D.slope a := by
  change (y.trans x.symm).trans x ∈ D.accepts
  rwa [show (y.trans x.symm).trans x = y by ext; simp]

end Gate

namespace Profile
variable (A : Profile P V)

def movers : Subgroup (Perm A.Names × AddAut V) where
  carrier := {p | Match A A p.1 p.2}
  one_mem' := Match.identity A
  mul_mem' := by
    intro p q hp hq
    exact Match.trans hq hp
  inv_mem' := by
    intro p hp
    exact Match.symm hp

def linear : A.movers →* AddAut V := (MonoidHom.snd _ _).comp A.movers.subtype

theorem injective : Function.Injective A.linear := by
  rintro ⟨⟨p,g⟩,u⟩ ⟨⟨q,h⟩,v⟩ eq
  change g = h at eq
  subst h
  have same : p = q := Match.unique (A := A) (B := A) (g := g) u v
  subst q
  rfl

end Profile

end QIso.Outline


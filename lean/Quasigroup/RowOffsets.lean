import Quasigroup.TranslationRow

/-! Offsets are indexed by source rows. The value rule on an
arbitrary point proves the composition law with its correct order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {X : Type w} [AddAction A X] [MulAction G X]
  {R : Type r} [AddCommGroup R] {Z : Type s} {n : ℕ}

namespace Normalizer
variable (d : Normalizer G A X)

def offset (g : G) (i : Row A X R) : R :=
  (d.send g i).value (g • origin i.pos)

theorem carry (g : G) (i : Row A X R) {x : X} (m : name A x = i.pos) :
    (d.send g i).value (g • x) = i.value x + d.offset g i := by
  obtain ⟨a,rfl⟩ := (name_fiber _ _).mp m
  rw [d.act,(d.send g i).shift (x := g • origin i.pos) rfl,i.argument,d.send_apply,
    map_inv,AddAut.apply_inv_self]
  rfl

theorem compose (g h : G) (i : Row A X R) :
    d.offset (g*h) i = d.offset h i + d.offset g (d.send h i) := by
  rw [offset,send_mul,mul_smul]
  exact d.carry g (d.send h i) (x := h • origin i.pos) rfl

def perm (R : Type r) [AddCommGroup R] : G →* Equiv.Perm (Row A X R) where
  toFun g := {
    toFun := d.send g
    invFun := d.send g⁻¹
    left_inv := fun i => by rw [←send_mul,inv_mul_cancel,send_one]
    right_inv := fun i => by rw [←send_mul,mul_inv_cancel,send_one] }
  map_one' := Equiv.ext d.send_one
  map_mul' g h := Equiv.ext (d.send_mul g h)

def rows (R : Type r) [AddCommGroup R] : Action G (Row A X R) A R where
  perm := d.perm R
  offset := d.offset
  compose := d.compose
  L := Row.L
  transport g := ⟨d.ρ g⁻¹,d.send_apply g⟩

theorem perm_apply (g : G) (i : Row A X R) :
    (d.rows R).perm g i = d.send g i := rfl

def IsTranslation (g : G) (a : A) := d.ρ g = 1 ∧ ∀ x : X, g • x = a +ᵥ x

variable {d} {g : G} {a : A} (h : d.IsTranslation g a)
include h

theorem fixed_row (i : Row A X R) : d.send g i = i := by
  refine Row.ext ?_ (fun x => ?_)
  · change name A (g • origin i.pos) = i.pos
    rw [h.2,own,origin_name]
  rw [send_apply,map_inv,h.1,inv_one]
  rfl

theorem translation_perm (R : Type r) [AddCommGroup R] : (d.rows R).perm g = 1 :=
  Equiv.ext (fixed_row h)

theorem translation_offset (R : Type r) [AddCommGroup R] :
    (d.rows R).offset g = imageRows (d.rows R).L a := by
  funext i
  change d.offset g i = i.L a
  rw [offset,fixed_row h,h.2,i.argument]

end Normalizer
end QIso.Shifts

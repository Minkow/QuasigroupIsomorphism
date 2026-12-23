import Quasigroup.UnitReduction
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! A successful affine comparison vJ determines the zero stabilizer
by conjugation. Its image under reduction is exactly the image of
the isometry group at the next level. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Layer
open MulOpposite
universe u
variable {R : Type u} [Ring R] [StarRing R] (L : Layer R)

def conjugateBy (v : L.approx) : L.approx →* Rˣ :=
  L.approx.subtype.comp (MulAut.conj v).toMonoidHom

theorem zero_iff (g : L.approx) :
    L.move g = 0 ↔ L.reduce g.val ∈ (exactGroup R).map L.reduce := by
  rw [L.exact_image,Subtype.ext_iff]
  rfl

theorem transfer {q : L.space} {v : L.approx} (ok : (L.centered q).error v = -q)
    (g : L.approx) : (L.centered q).error (g*v) = -q ↔ L.move g = 0 := by
  have h : L.move v + v • q = 0 := by
    rw [L.centered_eq,sub_eq_iff_eq_add] at ok
    rw [ok,neg_add_cancel]
  rw [L.centered_eq,L.cocycle,mul_smul,add_assoc,← smul_add,h,smul_zero,add_zero,
    sub_eq_iff_eq_add,neg_add_cancel]

theorem conjugated {q : L.space} {v : L.approx} (ok : (L.centered q).error v = -q)
    (g : L.approx) : v⁻¹*g*v ∈ (L.centered q).homogeneous ↔ L.move g = 0 := by
  rw [← L.transfer ok g,(L.centered q).full_coset ok]
  change _ ↔ v⁻¹*(g*v) ∈ (L.centered q).homogeneous
  rw [mul_assoc]

theorem recover {q : L.space} {v : L.approx} (ok : (L.centered q).error v = -q) :
    ((L.centered q).homogeneous.map (L.conjugateBy v)).map L.reduce =
      (exactGroup R).map L.reduce := by
  apply le_antisymm
  · rintro _ ⟨_,⟨h,hh,rfl⟩,rfl⟩
    change L.reduce (v*h*v⁻¹).val ∈ _
    rw [← L.zero_iff,← L.conjugated ok]
    rwa [show v⁻¹ * (v * h * v⁻¹) * v = h from by group]
  rintro _ ⟨x,hx,rfl⟩
  have a : x ∈ L.approx :=
    L.approx_of_exact_image x (Subgroup.mem_map_of_mem L.reduce hx)
  let g : L.approx := ⟨x,a⟩
  have t := (L.conjugated ok g).mpr ((L.zero_iff g).mpr (Subgroup.mem_map_of_mem L.reduce hx))
  refine ⟨x,⟨_,t,?_⟩,rfl⟩
  change (v*(v⁻¹*g*v)*v⁻¹).val = g.val
  congr 1
  group

end QIso.Congruence.Layer

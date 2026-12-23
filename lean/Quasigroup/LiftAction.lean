import Quasigroup.PermuteFactors
import Quasigroup.NewKernel

/-! Conjugation permutes the positions. Only the projection of a
lift to the base can affect the permutation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active.Extension
open Subgroup Diagonal Equiv
universe u v w t s r
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} (D : Extension T π)

def asKernel : (∀ i, T i) ≃* π.ker :=
  MulEquiv.ofBijective (D.shift.codRestrict π.ker D.projected) ⟨fun _ _ e =>
    D.inj (congrArg Subtype.val e),fun y => by
      obtain ⟨x,ex⟩ := (D.fiber y.val).mp y.property
      exact ⟨x,Subtype.ext ex⟩⟩

def byLift : H →* MulAut (∀ i, T i) where
  toFun h := (D.asKernel.trans (MulAut.conjNormal h)).trans D.asKernel.symm
  map_one' := by
    apply MulEquiv.ext
    intro z
    rw [MulEquiv.trans_apply,MulEquiv.trans_apply,map_one]
    exact D.asKernel.symm_apply_apply z
  map_mul' h g := by
    apply MulEquiv.ext
    intro z
    simp only [MulEquiv.trans_apply,map_mul,MulAut.mul_apply,MulEquiv.apply_symm_apply]

theorem conjugate (g : H) (x : ∀ i, T i) :
    D.shift (D.byLift g x) = g * D.shift x * g⁻¹ := by
  change (D.asKernel (D.asKernel.symm (MulAut.conjNormal g (D.asKernel x)))).val = _
  rw [MulEquiv.apply_symm_apply,MulAut.conjNormal_apply]
  rfl

theorem by_shift (z : ∀ i, T i) : D.byLift (D.shift z) = MulAut.conj z := by
  apply MulEquiv.ext
  intro x
  apply D.inj
  rw [D.conjugate,MulAut.conj_apply,map_mul,map_mul,map_inv]

variable [Fintype I] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, Nonabelian (T i))

def move : H →* Perm I := (Positions.action na).comp D.byLift

theorem move_shift (z : ∀ i, T i) : D.move na (D.shift z) = 1 := by
  rw [move,MonoidHom.comp_apply,by_shift,Positions.inner]

theorem move_base {g h : H} (e : π g = π h) : D.move na g = D.move na h := by
  obtain ⟨z,hz⟩ := (D.fiber (g⁻¹*h)).mp (by rw [map_mul,map_inv,e,inv_mul_cancel])
  have hx := D.move_shift na z
  rwa [hz,map_mul,map_inv,inv_mul_eq_one] at hx

theorem track (g : H) (z : ∀ i, T i) (i : I) :
    D.byLift g z (D.move na g i) = 1 ↔ z i = 1 := Positions.tracks na (D.byLift g) i z

end QIso.Glue.Active.Extension

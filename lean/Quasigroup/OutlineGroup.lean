import Quasigroup.OutlineNecessity

/-! Composition and reversal of the actual point and auxiliary maps. -/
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
variable {e : α ≃ β} {b : A.Root ≃ B.Root}
namespace Actual
variable (u : Actual A B e g)

omit [Fintype α] in
theorem identity (A : Profile P V) : Actual A A (Equiv.refl _) (AddEquiv.refl _) :=
  ⟨P.iso_id,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

include u
omit [Fintype α] [Fintype β] [Fintype γ]

theorem symm : Actual B A e.symm g.symm := by
  constructor
  · exact P.iso_symm Q u.prod
  · intro y
    simpa only [apply_symm_apply] using (u.base (e.symm y)).symm
  · intro a
    simpa only [AddEquiv.apply_symm_apply] using (u.flag (g.symm a)).symm
  · intro a b
    simpa only [AddEquiv.apply_symm_apply] using (u.tie (g.symm a) (g.symm b)).symm
  intro y a
  simpa only [apply_symm_apply,AddEquiv.apply_symm_apply] using (u.pos (e.symm y) (g.symm a)).symm

theorem trans {r : β ≃ γ} {t : W ≃+ Y} (v : Actual B C r t) :
    Actual A C (e.trans r) (g.trans t) :=
  ⟨P.iso_trans Q R u.prod v.prod,fun x => (u.base x).trans (v.base _),
    fun a => (u.flag a).trans (v.flag _),fun a b => (u.tie a b).trans (v.tie _ _),
    fun x a => (u.pos x a).trans (v.pos _ _)⟩

end Actual

end QIso.Outline


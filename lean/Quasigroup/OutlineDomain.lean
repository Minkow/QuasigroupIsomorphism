import Quasigroup.OutlineEvaluate
import Quasigroup.CarryNewKernel

/-! Conjugate the visible point action to the smaller table on which the joint comparison was solved. -/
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
variable {D : Gate A.Root B.Root}
open Follow
variable {δ : Type u} [Fintype δ] {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
  {f r : Perm δ}
namespace Place
variable (a : Place A H H') (t : Place B K K') (o : Sheet H K)
open Carry Factors
variable {v : Sheet H' K'} (y : Hit v) {n k : ℕ}

def domain : y.group →* Perm α :=
  a.copy.symm.permCongrHom.toMonoidHom.comp (v.action y.record)

omit [Fintype α] [Fintype δ] [Add V]

theorem domain_faithful : Function.Injective (a.domain y) :=
  a.copy.symm.permCongrHom.injective.comp (v.faithful y.record)

theorem intern (p : y.group) (x : α) : a.i (a.domain y p x) = p.val (a.i x) := by
  have u := a.copy.apply_symm_apply (v.action y.record p (a.copy x))
  exact congrArg Subtype.val u

theorem dom_iso (p : y.group) : P.Iso P (a.domain y p) := by
  intro x z
  apply a.i.injective
  rw [a.intern,a.prod,y.product p.property _ (a.mem x) _ (a.mem z),a.prod,a.intern,a.intern]

end Place

end QIso.Outline


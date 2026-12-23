import Quasigroup.CoarseModel

/-! For the second child one must retain the entire preimage of
the source group returned by the first child. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active.Extension
open Subgroup Diagonal Equiv
universe u v w t s r
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} (D : Extension T π)

variable {Q : Type w} [Group Q] {q : H →* Q}

namespace LayerQuotient
variable {D} (L : D.LayerQuotient q)

variable (C : Subgroup Q)

def finerBase (q : H →* Q) (C : Subgroup Q) : C.comap q →* C :=
  (q.restrict (C.comap q)).codRestrict _ fun x => x.property

include L in
theorem agrees (x y : C.comap q) (e : finerBase q C x = finerBase q C y) :
    π x.val = π y.val := by
  have eq : q x.val = q y.val := congrArg Subtype.val e
  rw [← L.base_eq x.val,← L.base_eq y.val,eq]

theorem inj : Function.Injective (D.shift.comp (product (incl T))) := by
  intro x y e
  have h : product (incl T) x = product (incl T) y := D.inj e
  exact funext fun i => Subtype.ext (congrFun h i)

include L in
theorem allowed (z : ∀ i, lower T i) : D.shift (product (incl T) z) ∈ C.comap q :=
  Subgroup.mem_comap.mpr (by rw [(L.kernel_eq _).mpr ⟨z,rfl⟩]; exact C.one_mem)

def fine : Extension (lower T) (finerBase q C) where
  shift := (D.shift.comp (product (incl T))).codRestrict _ (L.allowed C)
  inj := fun _ _ h => inj (D := D) (congrArg Subtype.val h)
  fiber x := by
    rw [Subtype.ext_iff]
    change q x.val = 1 ↔ _
    rw [L.kernel_eq]
    exact exists_congr fun _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem motion_fine (m : D.Respects) : (L.fine C).Respects :=
  m.induced (C.comap q).subtype (incl T) (fun _ => rfl) (fun _ => Subtype.val_injective)

end LayerQuotient
end QIso.Glue.Active.Extension

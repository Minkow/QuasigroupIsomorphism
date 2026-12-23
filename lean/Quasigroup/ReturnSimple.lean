import Quasigroup.SingleChanges
import Quasigroup.Cocycle

/-! Transport the single-component changes to actual generators of
the legal source subgroup for a comparison. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

variable {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}

namespace Model
variable (m : Model D B A)

include m in
theorem fresh : (D.shift.comp A.kernel.subtype).range = B.source ⊓ π.ker := by
  rw [MonoidHom.range_comp,Subgroup.range_subtype]
  ext g
  rw [Subgroup.mem_map,mem_inf,MonoidHom.mem_ker]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(m.true_kernel x).mpr ((A.member _).mp hx),D.projected x⟩
  rintro ⟨h,e⟩
  obtain ⟨x,rfl⟩ := (D.fiber _).mp e
  exact ⟨x,(A.member _).mpr ((m.true_kernel x).mp h),rfl⟩

end Model

namespace SimpleBuild
variable (F : SimpleBuild K) [Fintype I] [Nonempty J] (full : A.Full) (m : Model D B A)

def changes (D : Extension K π) : Set H :=
  (D.shift.comp A.kernel.subtype) '' Set.range (F.single full)

include m in
theorem exact_changes : Subgroup.closure (F.changes full D) = B.source ⊓ π.ker := by
  rw [changes,← MonoidHom.map_closure,F.closure,← MonoidHom.range_eq_map,m.fresh]

include m in
theorem generators (L : Set H) (legal : L ⊆ B.source)
    (covers : Subgroup.closure (π '' L) = B.source.map π) :
    Subgroup.closure (L ∪ F.changes full D) = B.source :=
  Gluing.generate_lifts π _ _ _ legal covers (F.exact_changes full m)

include m in
theorem return_coset (L : Set H) (legal : L ⊆ B.source)
    (covers : Subgroup.closure (π '' L) = B.source.map π)
    {r : H} (hr : ∀ j, B.ok r j) (h : H) :
    (∀ j, B.ok h j) ↔ h ∈ coset r (Subgroup.closure (L ∪ F.changes full D)) := by
  rw [F.generators full m _ legal covers]
  exact B.translate hr h

end SimpleBuild
end QIso.Glue.Active

import Quasigroup.LocatedScope

/-! Every matching of the ambient tables restricts to a matching in the smaller table with the correct new mark. Orbit parameters transport through the same square. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
  {H : Stage P} {K : Stage Q} {M : Stage R}

namespace Stage.Arrow
variable (f : H.Arrow K) (A : Finset H.Orbits)

theorem scoped_iff (x : α) :
    x ∈ H.spanned A ↔ f.e x ∈ K.spanned (A.image f.action) := by
  rw [← f.span]
  simp

omit [Fintype α] [Fintype β] in
theorem old_iff (x : α) : x ∈ H.S ↔ f.e x ∈ K.S := by
  change x ∈ (↑H.S : Set α) ↔ f.e x ∈ (↑K.S : Set β)
  rw [← f.carrier]
  simp

def restrictScope : (H.scope A).Arrow (K.scope (A.image f.action)) where
  e := f.e.subtypeEquiv (f.scoped_iff A)
  iso := Table.restrict_iso _ _ f.iso (f.scoped_iff A)
  carrier := by
    ext y
    obtain ⟨x,rfl⟩ := (f.e.subtypeEquiv (f.scoped_iff A)).surjective y
    rw [Set.mem_image_equiv,Equiv.symm_apply_apply]
    exact (H.scope_iff A x).trans ((f.old_iff _).trans (K.scope_iff (A.image f.action) (f.e.subtypeEquiv (f.scoped_iff A) x)).symm)

theorem ambient (i : (H.scope A).Orbits) :
    (K.includeScope (A.image f.action)).name ((f.restrictScope A).action i) =
      f.action ((H.includeScope A).name i) := by
  obtain ⟨x,rfl⟩ := (H.scope A).onto i
  rfl

theorem local_target :
    (H.localMark A).image (f.restrictScope A).action = K.localMark (A.image f.action) := by
  ext i
  obtain ⟨j,rfl⟩ := (f.restrictScope A).action.surjective i
  rw [K.local_iff,f.ambient]
  simp [H.local_iff]

theorem image_scope (D : Finset (H.scope A).Orbits) :
    (D.image (H.includeScope A).name).image f.action =
      (D.image (f.restrictScope A).action).image (K.includeScope (A.image f.action)).name := by
  rw [image_image,image_image]
  exact congrArg (fun u => D.image u) (funext fun i => (f.ambient A i).symm)

end Stage.Arrow

end QIso.Geometry


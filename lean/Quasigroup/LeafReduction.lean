import Quasigroup.LayerCall
import Quasigroup.GroupReply
import Quasigroup.ProjectTests
import Quasigroup.Cocycle

/-! The common return procedure for a terminal reduction. The
primitive solver supplies only the projected coset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active Factors
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a : ℕ} {b : V.Names → ℝ}

namespace Call
variable (C : Call V a b O)

structure Reduction (C : Call V a b O) where
  points : Set C.G
  shifts : Set C.H
  image : points = C.B.image
  kernel : Subgroup.closure shifts = C.B.source ⊓ C.proj.ker

namespace Reduction
variable {C} (R : C.Reduction)

inductive Return (R : C.Reduction) : Reply C.H → Prop
  | no (fail : R.points = ∅) : Return R .no
  | yes (r : C.H) (S : Set C.G) (f : ↥S → C.H)
      (projection : R.points = coset (C.proj r) (Subgroup.closure S))
      (rep : C.ok r) (lifts : ∀ s, C.proj (f s) = C.proj r*s.val ∧ C.ok (f s)) :
      Return R (.yes r (Set.range (fun s => r⁻¹*f s) ∪ R.shifts))

theorem exists_return : ∃ w, R.Return w := by
  rcases R.points.eq_empty_or_nonempty with e | ⟨b,hb⟩
  · exact ⟨_,.no e⟩
  rw [R.image] at hb
  obtain ⟨r,hr,ok⟩ := hb
  let S : Set C.G := C.B.source.map C.proj
  have eq : C.B.image = coset b (Subgroup.closure S) := by
    rw [C.B.image_eq ok,hr,show Subgroup.closure S = _ from Subgroup.closure_eq _]
  obtain ⟨a,f,ha,h,o,_⟩ := C.B.compare_lifts eq
  exact ⟨_,.yes a S f (by rw [R.image,eq,ha]) h (fun s => by rw [ha]; exact o s)⟩

variable {R} {w : Reply C.H}

theorem Return.correct (d : R.Return w) : w.Correct C.ok := by
  cases d with
  | no fail =>
    rw [Reply.rejected]
    rintro ⟨g,hg⟩
    have h : C.proj g ∈ C.B.image := ⟨g,rfl,hg⟩
    rw [← R.image,fail] at h
    exact h
  | yes r S f projection rep lifts =>
    let Y := Set.range (fun s => r⁻¹*f s)
    have legal : Y ⊆ C.B.source := by
      rintro _ ⟨s,rfl⟩
      exact (C.B.translate rep _).mp (lifts s).2
    have image : C.proj '' Y = S := by
      have e (s : ↥S) : C.proj (r⁻¹*f s) = s.val := by
        rw [map_mul,map_inv,(lifts s).1,inv_mul_cancel_left]
      apply Set.Subset.antisymm
      · rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
        rw [e]
        exact s.property
      exact fun y hy => ⟨_,⟨⟨y,hy⟩,rfl⟩,e ⟨y,hy⟩⟩
    have cover : Subgroup.closure (C.proj '' Y) = C.B.source.map C.proj := by
      rw [image]
      exact C.B.source_eq (R.image.symm.trans projection) rep rfl
    intro g
    change _ ↔ g ∈ coset r (Subgroup.closure (Y ∪ R.shifts))
    rw [Gluing.generate_lifts _ _ _ _ legal cover R.kernel]
    exact C.B.translate rep g

end Reduction
end Call
end QIso.Glue.Family

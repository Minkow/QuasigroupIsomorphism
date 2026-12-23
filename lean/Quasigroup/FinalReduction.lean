import Quasigroup.PowerStep
import Quasigroup.NormRoutine

/-! Moving the complete answer from the last, faithful quotient
back to the original star ring, with no extra affine call. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Filtration
open TwoSidedIdeal
universe u
variable {R : Type u} [Ring R] (I : TwoSidedIdeal R)

variable [StarRing R] (hi : Stable I) (nil : I = ⊥)

def terminal (hi : Stable I) (nil : I = ⊥) :
    letI := adjoint I hi
    Step R (RingAt I) := by
  letI := adjoint I hi
  refine ⟨cut I,onto I,fun _ => rfl,?_⟩
  intro x y hx _
  have h := (killed I x).mp hx
  rw [nil,TwoSidedIdeal.mem_bot] at h
  rw [h,zero_mul]

include hi nil in
theorem faithful (x : Rˣ) (h : R) :
    letI := adjoint I hi
    norm ((terminal I hi nil).project x) = cut I h ↔ norm x = h := by
  letI := adjoint I hi
  change cut I (norm x) = cut I h ↔ _
  rw [show cut I (norm x) = cut I h ↔ norm x - h ∈ I from
    I.ringCon.eq.trans (I.rel_iff _ _),nil,TwoSidedIdeal.mem_bot,sub_eq_zero]

open Layer
include hi nil in
theorem full_group (S : Set (RingAt I)ˣ)
    (gen : letI := adjoint I hi
           Subgroup.closure S = exactGroup (RingAt I))
    (f : ↥S → Rˣ) (lifts : ∀ s, unitCut I (f s) = s.val) :
    Subgroup.closure (Set.range f) = exactGroup R := by
  letI := adjoint I hi
  let D := terminal I hi nil
  have a : D.layer.approx = exactGroup R := by
    ext x
    rw [D.approx]
    exact faithful I hi nil x 1
  have eq : D.project '' Set.range f = S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
      change unitCut I (f s) ∈ S
      rw [lifts]
      exact s.property
    exact fun x hx => ⟨f ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,lifts ⟨x,hx⟩⟩
  have ker : D.project.ker = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    have hz : unitCut I g = unitCut I 1 := (MonoidHom.mem_ker.mp hg).trans (map_one _).symm
    have q := (I.rel_iff _ _).mp (I.ringCon.eq.mp (show cut I g = cut I 1 from
      congrArg Units.val hz))
    rw [nil,TwoSidedIdeal.mem_bot,sub_eq_zero] at q
    exact Subgroup.mem_bot.mpr (Units.ext q)
  rw [← a,← Set.union_empty (Set.range f)]
  apply Gluing.generate_lifts D.project
  · rintro _ ⟨s,rfl⟩
    change f s ∈ D.layer.approx
    rw [D.approx]
    change unitCut I (f s) ∈ exactGroup (RingAt I)
    rw [lifts,← gen]
    exact Subgroup.subset_closure s.property
  · rw [eq,gen,D.image]
  rw [ker,inf_bot_eq,Subgroup.closure_empty]

open Glue

def finish (hi : Stable I) (nil : I = ⊥) (h : R)
    (a : letI := adjoint I hi
         Answer (cut I h)) : Answer h := by
  letI := adjoint I hi
  let D := terminal I hi nil
  obtain ⟨w,ok⟩ := a
  cases w with
  | no => exact ⟨.no,reject.mpr (D.reject h (reject.mp ok))⟩
  | yes y S =>
    let x := (D.up y⁻¹).choose
    have t := Reply.contains ok
    have hx : norm x = h := (faithful I hi nil x h).mp
      (by change norm (D.project x) = _; rw [show D.project x = y⁻¹ from (D.up y⁻¹).choose_spec]; exact t)
    have gen := full_group I hi nil S (source ok) (fun s => (D.up s.val).choose)
      (fun s => (D.up s.val).choose_spec)
    exact ⟨_,accept hx gen⟩

end QIso.Congruence.Filtration

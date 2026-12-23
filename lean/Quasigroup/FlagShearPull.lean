import Quasigroup.FlagShearDescend
import Quasigroup.ShortAnswer

/-! Pull a complete quotient answer through any surjection given generators of its kernel. One kernel list suffices even when many generators must be lifted. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagShear
open Shifts Short Schreier Shifts.Board
universe u v w z
variable {G : Type u} [Group G] {H N : Subgroup G} {e t : ℕ}
variable {D : Type v} [Group D] (π : G →* D) (onto : Function.Surjective π)

variable [Finite G] (K : List G) (gen : groupOf K = π.ker)

def lift (π : G →* D) (onto : Function.Surjective π) (K : List G) :=
  (Sims.Lifter.mk K (back π onto))

include gen

theorem full {s : State D} {U : D → Prop} (valid : (reply s).Correct U) :
    (reply ((lift π onto K).pull s)).Correct (fun g => U (π g)) := by
  obtain ⟨S,_,sg,_⟩ := Short.subset (Set.univ : Set G)
  rw [Subgroup.closure_univ] at sg
  have f : Sims.Exact (lift π onto K) π S := by
    refine ⟨?_,fun c _ => ⟨by rw [sg]; trivial,lifted π onto c⟩⟩
    rw [sg,inf_eq_right.mpr le_top]
    exact gen
  have h : (reply s).Correct (fun y => y ∈ (groupOf S).map π ∧ U y) := by
    rw [sg,Subgroup.map_top_of_surjective π onto]
    intro y
    simpa using valid y
  intro g
  exact (show U (π g) ↔ g ∈ groupOf S ∧ U (π g) by simp [sg]).trans (f.pull h g)

theorem last (b : Board G) (fix : b.Fixed π.ker) {s : State D}
    (valid : letI := induced π onto b fix
      (reply s).Correct (fun y => ∀ x, b.source x = b.target (y • x))) :
    (reply ((lift π onto K).pull s)).Correct b.Match :=
  fun g => (as_quotient π onto b fix g).trans (full π onto K gen valid g)

end QIso.FlagShear


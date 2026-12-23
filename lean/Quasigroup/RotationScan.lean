import Quasigroup.RotationCode

/-! Enumerate rotations and choose one from their common set.
Any deterministic selection rule works, including least rotation.
A period test compares all entries at once. -/
set_option autoImplicit false
namespace QIso.Shifts
universe u v w r s t
variable {R : Type r} [AddCommGroup R] {Z : Type s}

namespace Code
open Finset
variable [Fintype R] [DecidableEq Z]

def orbit (F : R → Z) := univ.image (rotate F)

theorem present (F : R → Z) : (orbit F).Nonempty :=
  ⟨_,mem_image_of_mem (rotate F) (mem_univ 0)⟩

theorem orbit_eq (F : R → Z) (a : R) : orbit (rotate F a) = orbit F := by
  ext T
  simp only [orbit,mem_image,mem_univ,true_and,rotate_add]
  exact ⟨fun ⟨b,h⟩ => ⟨b+a,h⟩,fun ⟨b,h⟩ => ⟨b-a,by rwa [sub_add_cancel]⟩⟩

abbrev Picker (R : Type r) (Z : Type s) := ∀ S : Finset (R → Z), S.Nonempty → ↥S

variable (pick : Picker R Z)

def chosen (F : R → Z) := (pick (orbit F) (present F)).val

theorem chosen_eq (F : R → Z) (a : R) : chosen pick (rotate F a) = chosen pick F := by
  have w {S T : Finset (R → Z)} (s : S.Nonempty) (t : T.Nonempty) (e : S = T) :
      (pick S s).val = (pick T t).val := by subst T; rfl
  exact w _ _ (orbit_eq F a)

variable (L : List R)

def looks (F : R → Z) (a : R) := decide (∀ j, F (j+a) = chosen pick F j)

def turn (F : R → Z) := (L.find? (looks pick F)).getD 0

theorem hits (all : ∀ a, a ∈ L) (F : R → Z) :
    Align F (chosen pick F) (turn pick L F) := by
  obtain ⟨a,_,e⟩ := mem_image.mp (pick (orbit F) (present F)).property
  have h : (L.find? (looks pick F)).isSome :=
    List.find?_isSome.mpr ⟨a,all a,decide_eq_true (congrFun e)⟩
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp h
  have k := List.find?_some hb
  rw [turn,hb]
  unfold looks at k
  dsimp only [Align,Option.getD_some]
  exact of_decide_eq_true k

variable [DecidableEq R]

def scan (all : ∀ a, a ∈ L) : Code R Z where
  template := chosen pick
  shift := turn pick L
  free F := !decide (∃ a, a ≠ (0:R) ∧ ∀ j, F (j+a) = F j)
  hit := hits pick L all
  inv := chosen_eq pick
  aperiodic F := by simp [Periodic]

def least [LinearOrder (R → Z)] : Picker R Z :=
  fun S h => ⟨S.min' h,S.min'_mem h⟩

noncomputable def any (R : Type r) (Z : Type s) [AddCommGroup R]
    [Fintype R] [DecidableEq R] [DecidableEq Z] : Code R Z :=
  scan (fun _ h => ⟨h.choose,h.choose_spec⟩) univ.toList (fun a => by simp)

end Code
end QIso.Shifts

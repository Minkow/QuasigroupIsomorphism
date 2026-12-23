import Quasigroup.CutBundleSearch

/-! The search succeeds exactly when some choice of one coordinate per simple quotient is faithful. -/
set_option autoImplicit false
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

variable (q : ∀ i, Component (X i)) (onto : ∀ i, Function.Surjective (π i))
    (pf : Perfect (⊤ : Subgroup G))
    (sep : ∀ x y, (∀ i, π i x = π i y) → x = y)

open Short
variable (L : List G) (K : I → List G) [∀ i, DecidableEq (X i)]
  (gen : groupOf L = ⊤) (ker : ∀ i, groupOf (K i) = (π i).ker)
  {s r : List I} (all : ∀ i, i ∈ s)

variable [DecidableEq I]
include q onto gen ker all

theorem improved : Choice π (improve π L K s).toFinset := by
  have h := choice π q onto L K gen ker all
  have b : ∀ j ∈ (scan π L K s).toFinset, scalar π j = scalar π (better π L K s j) :=
    fun j a => same_key π q onto L K gen ker all (h.live j a)
  simp only [List.mem_toFinset] at b
  constructor
  · intro i hi
    obtain ⟨j,a,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    rw [←b j a]
    exact h.live j (List.mem_toFinset.mpr a)
  · intro i hi j hj eq
    obtain ⟨k,a,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨t,d,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    rw [←b k a,←b t d] at eq
    exact congrArg (better π L K s) (h.distinct k (List.mem_toFinset.mpr a) t
      (List.mem_toFinset.mpr d) eq)
  intro i a
  obtain ⟨j,c,d⟩ := h.covers i a
  have t := List.mem_toFinset.mp c
  exact ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,t,rfl⟩),(b j t).symm.trans d⟩

include pf sep

theorem improved_exact :
    succeeds π L K s = true ↔ Function.Injective (sample π (improve π L K s).toFinset) := by
  have t := improved π q onto L K gen ker all
  exact (fits_all π q onto L K gen ker all t).trans (exact_iff π q onto pf sep t).symm

theorem optimal :
    succeeds π L K s = true ↔ ∃ J : Finset I, Choice π J ∧ Function.Injective (sample π J) := by
  refine ⟨fun h => ⟨_,improved π q onto L K gen ker all,
    (improved_exact π q onto pf sep L K gen ker all).mp h⟩,?_⟩
  rintro ⟨J,e,inj⟩
  have h := least_of_injective π q onto pf e inj
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨j,a,rfl⟩ := List.mem_map.mp hi
  have t := (choice π q onto L K gen ker all).live j (List.mem_toFinset.mpr a)
  obtain ⟨k,m,b⟩ := e.covers j t
  have u := same_key π q onto L K gen ker all t
  apply (fits_iff π q onto L K gen ker all (u ▸ t)).mpr
  exact found_least π q onto L K gen ker all t b.symm (fun l c => h ⟨k,m⟩ l c.symm)

end QIso.Cut


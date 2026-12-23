import Quasigroup.IndependentFamily

/-! Only the sets in the rank budget are subject to the closure laws.
The exchange proof uses one replacement at a time. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u
variable {A : Type u} [DecidableEq A] {n : ℕ}

structure ShortClosure (A : Type u) [DecidableEq A] (n : ℕ) where
  cl : Finset A → Set A
  mem : ∀ {S : Finset A}, S.card ≤ n → ∀ {a}, a ∈ S → a ∈ cl S
  up : ∀ {S T : Finset A}, T.card ≤ n → S ⊆ T → cl S ⊆ cl T
  fix : ∀ {S : Finset A}, S.card < n → ∀ {x}, x ∈ cl S → cl (insert x S) = cl S
  swap : ∀ {S : Finset A}, S.card < n → ∀ {x y}, y ∈ cl (insert x S) → y ∉ cl S →
    x ∈ cl (insert y S)

namespace ShortClosure
variable (C : ShortClosure A n) {I S T U : Finset A} {a b : A}

def Free (I : Finset A) := I.card ≤ n ∧ ∀ i ∈ I, i ∉ C.cl (I.erase i)

theorem free_empty : C.Free ∅ := by simp [Free]

theorem subset (h : C.Free T) (le : S ⊆ T) : C.Free S :=
  ⟨(card_le_card le).trans h.1,fun i hi e => h.2 i (le hi)
    (C.up ((card_le_card (erase_subset _ _)).trans h.1) (erase_subset_erase i le) e)⟩

theorem push (h : C.Free I) (small : I.card < n) (new : a ∉ C.cl I) :
    C.Free (insert a I) := by
  have away : a ∉ I := fun ha => new (C.mem h.1 ha)
  refine ⟨(card_insert_le _ _).trans small,?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hi
  · rwa [erase_insert away]
  have ne : x ≠ a := fun he => away (he ▸ hi)
  rw [erase_insert_of_ne ne.symm]
  intro bad
  have lt : (I.erase x).card < n := (card_le_card (erase_subset _ _)).trans_lt small
  have ha := C.swap lt bad (h.2 x hi)
  rw [insert_erase hi] at ha
  contradiction

theorem push_iff (away : a ∉ I) :
    C.Free (insert a I) ↔ C.Free I ∧ I.card < n ∧ a ∉ C.cl I := by
  constructor
  · intro h
    have small := h.1
    rw [card_insert_of_notMem away] at small
    have fresh := h.2 a (mem_insert_self a _)
    rw [erase_insert away] at fresh
    exact ⟨C.subset h (subset_insert _ _),small,fresh⟩
  · rintro ⟨h,small,fresh⟩
    exact C.push h small fresh

/-- Move a point from a prescribed independent set into a spanning set,
preserving both its size and closure and losing none of the common points. -/
theorem trade (small : S.card < n) (h : C.Free I) (ha : a ∈ I) (new : a ∉ S)
    (span : a ∈ C.cl S) :
    ∃ b ∈ S, b ∉ I ∧ C.cl (insert a (S.erase b)) = C.cl S := by
  let D := S.powerset.filter fun U => a ∈ C.cl U
  obtain ⟨U,hU,least⟩ := exists_min_image D card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),span⟩⟩
  obtain ⟨us,z⟩ := mem_filter.mp hU
  have sub := mem_powerset.mp us
  have bad : ¬ U ⊆ I := by
    intro t
    have e : U ⊆ I.erase a := fun i hi => mem_erase.mpr
      ⟨fun he => new (he ▸ sub hi),t hi⟩
    exact h.2 a ha (C.up ((card_le_card (erase_subset _ _)).trans h.1) e z)
  obtain ⟨b,bu,bi⟩ := not_subset.mp bad
  have no : a ∉ C.cl (U.erase b) := by
    intro he
    exact (card_lt_card (erase_ssubset bu)).not_ge (least _
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),he⟩))
  have small' : (U.erase b).card < n :=
    (card_le_card ((erase_subset _ _).trans sub)).trans_lt small
  have eq : a ∈ C.cl (insert b (U.erase b)) := by rwa [insert_erase bu]
  have size : (insert a (S.erase b)).card ≤ S.card := by
    have lt := card_lt_card (erase_ssubset (sub bu))
    exact (card_insert_le _ _).trans lt
  have hb := C.up (size.trans small.le) (insert_subset_insert a (erase_subset_erase b sub))
    (C.swap small' eq no)
  refine ⟨b,sub bu,bi,?_⟩
  rw [← C.fix (size.trans_lt small) hb,insert_comm b a,insert_erase (sub bu),C.fix small span]

end ShortClosure
end QIso.Geometry

import Quasigroup.LocatedTouched

/-! Read a list of old orbit names backwards and keep a name exactly when its orbit enlarges the current generated subtable. -/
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

namespace Stage
variable (H : Stage P) (A : Finset H.Orbits)

def spanList (r : List H.Orbits) := H.spanned r.toFinset

def scan : List H.Orbits → List H.Orbits
  | [] => []
  | i::t =>
    let r := scan t
    if H.spanList (i::r) = H.spanList r then r else i::r

inductive Strict (H : Stage P) : List H.Orbits → Prop
  | nil : H.Strict []
  | cons {i r} (tail : H.Strict r) (gain : H.spanList (i::r) ≠ H.spanList r) :
      H.Strict (i::r)

theorem filtered (l : List H.Orbits) : H.Strict (H.scan l) ∧ List.Sublist (H.scan l) l := by
  induction l with
  | nil => exact ⟨.nil,.slnil⟩
  | cons i l ih =>
    simp only [scan]
    split
    · exact ⟨ih.1,ih.2.cons _⟩
    next h => exact ⟨.cons ih.1 h,ih.2.cons₂ _⟩

theorem insert_le {B D : Finset H.Orbits} (inc : H.spanned B ⊆ H.spanned D) (i : H.Orbits) :
    H.spanned (insert i B) ⊆ H.spanned (insert i D) := by
  intro x hx
  apply P.gen_le (H.saturated _) _ (H.member.mp hx)
  intro y hy
  rcases hy with e|h
  · exact H.contains _ ((H.root_iff y).mp e)
  rcases mem_insert.mp h with e|h
  · exact H.contains_name (mem_insert.mpr (Or.inl e))
  exact H.expansion_le _ (subset_insert i D) (inc (H.contains_name h))

theorem scan_span (l : List H.Orbits) : H.spanList (H.scan l) = H.spanList l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have e : H.spanList (i::H.scan l) = H.spanList (i::l) := by
      simp only [spanList,List.toFinset_cons]
      exact Subset.antisymm (H.insert_le (le_of_eq ih) i) (H.insert_le (le_of_eq ih.symm) i)
    rw [scan]
    split
    next h => exact h.symm.trans e
    exact e

end Stage

end QIso.Geometry


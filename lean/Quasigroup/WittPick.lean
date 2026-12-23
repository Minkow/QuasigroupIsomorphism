import Quasigroup.WittModel

/-! Finite table lookup with a specified fallback on invalid data. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]


section
variable {α : Type v} (l : List α) (t : α → Bool) (z : α)

def pick := (l.find? t).getD z

theorem picked (h : ∃ x ∈ l, t x = true) : pick l t z ∈ l ∧ t (pick l t z) = true := by
  rw [pick]
  cases a : l.find? t with
  | none =>
    obtain ⟨x,u,e⟩ := h
    exact False.elim (List.find?_eq_none.mp a x u e)
  | some w => exact ⟨List.mem_of_find?_eq_some a,List.find?_some a⟩

def elements (α : Type v) [Finite α] : List α :=
  letI := Fintype.ofFinite α
  Finset.univ.toList

variable [Finite α]

theorem present (x : α) : x ∈ elements α := by
  letI := Fintype.ofFinite α
  exact Finset.mem_toList.mpr (Finset.mem_univ x)

theorem number (α : Type v) [Finite α] : (elements α).length = Nat.card α := by
  letI := Fintype.ofFinite α
  rw [elements,Finset.length_toList,Finset.card_univ,Nat.card_eq_fintype_card]

theorem locate (h : ∃ x, t x = true) : t (pick (elements α) t z) = true := by
  obtain ⟨x,e⟩ := h
  exact (picked _ t z ⟨x,present x,e⟩).2
end

end QIso.Polar


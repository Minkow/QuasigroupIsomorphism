import Quasigroup.NormAnswer

/-! Unpack a certified successful answer without repeating the search.
The stored representative is the inverse of the norm solution. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Congruence
open Glue
universe u
variable {R : Type u} [Ring R] [StarRing R]

structure Success (h : R) where
  x : Rˣ
  eq : norm x = h
  S : Set Rˣ
  gen : Subgroup.closure S = Layer.exactGroup R

namespace Answer
variable {h : R}

def hit (a : Answer h) := a.val ≠ .no

theorem hit_iff (a : Answer h) : hit a ↔ ∃ x, norm x = h := by
  rcases a with ⟨_|⟨x,S⟩,ha⟩
  · exact iff_of_false (fun k => k rfl) (reject.mp ha)
  exact iff_of_true (by simp [hit]) ⟨x⁻¹,(show answers h x from Reply.contains ha)⟩

def require (a : Answer h) (ok : hit a) : Success h := by
  rcases a with ⟨_|⟨x,S⟩,ha⟩
  · exact (ok rfl).elim
  exact ⟨x⁻¹,(show answers h x from Reply.contains ha),S,source ha⟩

end Answer

def Success.out {h : R} (s : Success h) : Answer h := ⟨_,accept s.eq s.gen⟩

end QIso.Congruence

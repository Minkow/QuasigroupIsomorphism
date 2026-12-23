import Supplement.Ranking.First
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A table of first occurrences

The stored table has one entry per slot and remembers the charge
incurred in computing it. Replacing the equality procedure by any
other correct procedure changes no stored label.
-/
set_option autoImplicit false
namespace QIso.Supplement.Ranking
universe u v
variable {N : ℕ} {Z : Type v} {X : Type u}

abbrev Codes (N : ℕ) := Vector (Fin N × ℕ) N

def lookup (a : Codes N) (i : Fin N) := a[i.val].1

def work (a : Codes N) : ℕ := ∑ i : Fin N, a[i.val].2

namespace Comparison
variable (c d : Comparison Z) (v : Fin N → Z)

def build : Codes N := Vector.ofFn (c.slot v)

theorem read (i : Fin N) : (c.build v)[i.val] = c.slot v i :=
  Vector.getElem_ofFn i.isLt

theorem work_bound (t : ℕ) (h : ∀ a b, (c.test a b).2 ≤ t) :
    work (c.build v) ≤ N*(N*(t+1)) := by
  calc
    _ ≤ ∑ _i : Fin N, N*(t+1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [read]
      simpa only [slot,List.length_finRange] using c.first_bound v t h (v i) (List.finRange N)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

def encode (e : X ≃ Fin N) (f : X → Z) := c.build (f ∘ e.symm)

theorem faithful (e : X ≃ Fin N) (f : X → Z) (x y : X) :
    lookup (c.encode e f) (e x) = lookup (c.encode e f) (e y) ↔ f x = f y := by
  rw [encode,lookup,lookup,read,read,slot_iff]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

theorem same (e : X ≃ Fin N) (f : X → Z) (x : X) :
    lookup (c.encode e f) (e x) = lookup (d.encode e f) (e x) := by
  rw [encode,encode,lookup,lookup,read,read,same_slot c d]

noncomputable def classicalTest (Z : Type v) : Comparison Z := by
  classical
  exact ⟨fun x y => (decide (x=y),0),fun _ _ => decide_eq_true_iff⟩

end Comparison
end QIso.Supplement.Ranking

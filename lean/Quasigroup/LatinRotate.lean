import Quasigroup.LatinTriple

/-! All six parastrophes are computed by the same finite lookup. The equivalence of the reordered cell test is pointwise in the three original symbols. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α]
  {P Q R : Table α} {n : ℕ}
variable {σ τ : Roles} {p q : Labels α} {a : Triple α}
  {g h : Perm (Point α)} (d : Miller.Order α)

variable (P : Table α) (σ : Roles)

omit [Fintype α] [DecidableEq α] in
theorem third (x y : α) : ∃! z, Cell P (move σ (three x y z)) := by
  have t (z : α) : Function.update (three x y x) 2 z = three x y z := by
    funext i
    fin_cases i <;> simp [three]
  simpa only [t] using fill P σ (three x y x) 2

def evaluate (x y : α) :=
  locate d (fun z => Cell P (move σ (three x y z))) (third P σ x y).exists

omit [Fintype α] in
theorem evaluate_iff (x y z : α) :
    (evaluate d P σ x y).val = z ↔ Cell P (move σ (three x y z)) :=
  ⟨by rintro rfl; exact (evaluate d P σ x y).property,
    fun h => (third P σ _ _).unique (evaluate d P σ x y).property h⟩

def rotate : Table α where
  mul x y := (evaluate d P σ x y).val
  left x := by
    rw [Function.bijective_iff_existsUnique]
    intro z
    have t (y : α) : Function.update (three x x z) 1 y = three x y z := by
      funext i
      fin_cases i <;> simp [three]
    simpa only [evaluate_iff,t] using fill P σ (three x x z) 1
  right y := by
    rw [Function.bijective_iff_existsUnique]
    intro z
    have t (x : α) : Function.update (three y y z) 0 x = three x y z := by
      funext i
      fin_cases i <;> simp [three]
    simpa only [evaluate_iff,t] using fill P σ (three y y z) 0

omit [Fintype α] in
theorem cell_iff (a : Triple α) : Cell (rotate d P σ) a ↔ Cell P (move σ a) :=
  (evaluate_iff d P σ (a 0) (a 1) (a 2)).trans (by rw [unpack])

end QIso.Latin


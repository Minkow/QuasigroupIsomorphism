import Quasigroup.FinalReduction
import Quasigroup.PowerLength

/-! The entire lifting recursion. The initial answer is only modulo
the given ideal. No global norm solution or isometry group is an
input. Each proper stage is a single affine subproblem, followed by
linear corrections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Filtration
open TwoSidedIdeal
universe u
variable {R : Type u} [Ring R] (I : TwoSidedIdeal R)

variable [StarRing R] (hi : Stable I) (h : R)

abbrev LevelAnswer (hi : Stable I) (h : R) (n : ℕ) : Type u :=
  letI := adjoint _ (stable I hi n)
  Answer (cut (power I n) h)

abbrev Task (hi : Stable I) (n : ℕ) :=
  letI := adjoint _ (stable I hi (n+1))
  letI := adjoint _ (stable I hi n)
  (advance I hi n).Routine

def climb (hi : Stable I) (h : R) (hs : star h = h) (k : ℕ)
    (base : LevelAnswer I hi h 0) (F : ∀ n < k, Task I hi n) (m : ℕ) (bound : m ≤ k) :
    LevelAnswer I hi h m := by
  induction m with
  | zero => exact base
  | succ m ih =>
    letI := adjoint _ (stable I hi (m+1))
    letI := adjoint _ (stable I hi m)
    let D := advance I hi m
    let f : D.Routine := F m bound
    have a : star (cut (power I (m+1)) h) = cut (power I (m+1)) h :=
      congrArg (cut (power I (m+1))) hs
    exact f.raise (cut (power I (m+1)) h) a (ih (Nat.le_of_succ_le bound))

def normTower (hi : Stable I) (h : R) (hs : star h = h) (k : ℕ) (nil : power I k = ⊥)
    (base : LevelAnswer I hi h 0) (F : ∀ n < k, Task I hi n) : Answer h :=
  finish _ (stable I hi k) nil h (climb I hi h hs k base F k le_rfl)

theorem bounded [Finite R] (hi : Stable I) (h : R) (hs : star h = h)
    (nil : ∃ k, power I k = ⊥) :
    ∃ k ≤ Nat.log2 (Nat.card R), power I k = ⊥ ∧
      Nonempty (LevelAnswer I hi h 0 → (∀ n < k, Task I hi n) → Answer h) := by
  obtain ⟨k,e,b⟩ := depth I nil
  exact ⟨k,b,e,⟨normTower I hi h hs k e⟩⟩

end QIso.Congruence.Filtration

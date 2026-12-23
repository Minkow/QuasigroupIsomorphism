import Quasigroup.StackRunner

/-! A real-valued decreasing bound suffices for exact coverage at finite fuel. A short run is sound even with insufficient fuel. -/
set_option autoImplicit false
namespace QIso.Stack
open Finset
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

variable {D : Script X Y} {w : X → ℝ} {rel : Y → Z → Prop} {good : X → Z → Prop}
  {x : X} {n k : ℕ}

theorem hit_stop (a : Option Y) (rel : Y → Z → Prop) (z : Z) :
    hit rel (.leaf a.toList) z ↔ ∃ y ∈ a.toList, rel y z := Iff.rfl

theorem hit_branch (t : Fin k → Search Y) (rel : Y → Z → Prop) (z : Z) :
    hit rel (.split k t) z ↔ ∃ i, hit rel (t i) z := by
  constructor
  · rintro ⟨y,⟨i,a⟩,b⟩
    exact ⟨i,y,a,b⟩
  rintro ⟨i,y,a,b⟩
  exact ⟨y,⟨i,a⟩,b⟩

theorem Exact.sound (d : Exact D rel good) (n : ℕ) (x : X) (z : Z) :
    hit rel (run D n x) z → good x z := by
  induction n generalizing x with
  | zero => simp [hit,run,Search.accepts]
  | succ n ih =>
    rw [d x z,run]
    cases D x with
    | stop t => exact id
    | fork _ _ c =>
      rw [Instruction.expand,hit_branch]
      rintro ⟨i,e⟩
      exact ⟨i,ih _ e⟩

theorem Sized.complete (s : Sized D w) (d : Exact D rel good) (fuel : w x < n) (z : Z) :
    good x z ↔ hit rel (run D n x) z := by
  induction n generalizing x with
  | zero => exact (not_lt.mpr (s.nonneg x) (by simpa using fuel)).elim
  | succ n ih =>
    have p := s.falls x
    rw [d x z,run]
    cases u : D x with
    | stop t => rfl
    | fork k a c =>
      rw [u,Instruction.decreases] at p
      rw [Instruction.expand,Instruction.means,hit_branch]
      apply exists_congr
      intro i
      rw [Nat.cast_succ] at fuel
      exact ih (x := c i) (by linarith [p i,log_pos a])

theorem Sized.result (s : Sized D w) (d : Exact D rel good) (fuel : w x < n) (z : Z) :
    good x z ↔ ∃ y ∈ collect (run D n x), rel y z :=
  (s.complete d fuel z).trans (hit_iff _ _ _)

theorem Sized.reject (s : Sized D w) (d : Exact D rel good) (fuel : w x < n)
    (live : ∀ y, ∃ z, rel y z) :
    (run D n x).empty = true ↔ ¬∃ z, good x z := by
  rw [Search.empty_iff]
  apply not_congr
  constructor
  · rintro ⟨y,p⟩
    obtain ⟨z,a⟩ := live y
    exact ⟨z,(s.complete d fuel z).mpr ⟨y,p,a⟩⟩
  rintro ⟨z,p⟩
  obtain ⟨y,e,_⟩ := (s.complete d fuel z).mp p
  exact ⟨y,e⟩

end QIso.Stack


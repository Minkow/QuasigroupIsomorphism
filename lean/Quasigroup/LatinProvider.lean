import Quasigroup.LatinLift
import Quasigroup.RecordProcedures
import Quasigroup.StateImage

/-! Any solver that returns the exact isomorphism coset can serve as the sole table subroutine. Project a representative and every generator by the same coordinate formula. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α]
  {P Q R : Table α} {n : ℕ}
variable {σ τ : Roles} {p q : Labels α} {a : Triple α}
  {g h : Perm (Point α)} (d : Miller.Order α)
variable (P Q : Table α) (a : α × α)

structure Provider (α : Type u) where
  run : Table α → Table α → State (Perm α)
  correct : ∀ P Q, (reply (run P Q)).Correct (P.Iso Q)

def classic (n : ℕ) : Provider (Fin n) where
  run P Q := (Miller.solve P Q).state
  correct P Q := (Records.matches_iff _ _).mp ((Miller.standard n).exact_solve P Q)

abbrev Entry (α : Type u) := Roles × α × α

variable (C : Provider α)

def issued (e : Entry α) := C.run (normalized d P a) (normalized d (rotate d Q e.1) e.2)

def projected (e : Entry α) :=
  Records.shift (origin d P (rotate d Q e.1) a e.2 e.1)
    (Sims.push (slope d P a) (issued d P Q a C e))

omit [Fintype α] in
theorem projected_iff (e : Entry α) (f : Perm (Point α)) :
    (reply (projected d P Q a C e)).denotes f ↔
      ∃ s, (normalized d P a).Iso (normalized d (rotate d Q e.1) e.2) s ∧
        act e.1 (extend d P (rotate d Q e.1) a e.2 s) = f := by
  rw [projected,Records.shift_eq,Sims.push_iff,issued]
  exact exists_congr fun s => and_congr (C.correct _ _ _).symm (by
    rw [eq_inv_mul_iff_mul_eq,lift_eq])

omit [Fintype α] in
theorem projected_size (e : Entry α) :
    ((projected d P Q a C e).map (·.2.length)) = ((issued d P Q a C e).map (·.2.length)) := by
  unfold projected Records.shift Sims.push
  cases issued d P Q a C e <;> simp

end QIso.Latin


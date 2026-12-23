import Quasigroup.SamplerPotential

/-! Use the supplied point order only to break ties in the conditional potential. -/
set_option autoImplicit false
namespace QIso.Sampler
open Finset
universe u v w t
variable {X : Type u} [DecidableEq X]
  [Zero X] {xs : List X} {F : Finset (Finset X)} {b : ℕ}

def next (xs : List X) (F : Finset (Finset X)) (P : List X) :=
  (xs.argmin fun x => potential F (x::P)).getD 0

theorem greedy (full : ∀ x, x ∈ xs) (F : Finset (Finset X)) (P : List X) (x : X) :
    potential F (next xs F P::P) ≤ potential F (x::P) := by
  unfold next
  cases e : xs.argmin (fun y => potential F (y::P)) with
  | none =>
    have z := full x
    rw [List.argmin_eq_none.mp e] at z
    exact (List.not_mem_nil z).elim
  | some a =>
    exact List.le_of_mem_argmin (f := fun y => potential F (y::P)) (m := a) (full x) e

def run (xs : List X) (F : Finset (Finset X)) : ℕ → List X
  | 0 => []
  | k+1 => let P := run xs F k; next xs F P :: P

theorem length_run (xs : List X) (F : Finset (Finset X)) (k : ℕ) :
    (run xs F k).length = k := by
  induction k <;> simp_all only [run,List.length_nil,List.length_cons]

variable [Fintype X] (full : ∀ x, x ∈ xs) (thin : Thin b F)
include full thin

theorem step (P : List X) :
    4*b*potential F (next xs F P::P) ≤ (4*b+1)*potential F P := by
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := X))
  let R := potential F (next xs F P::P)
  calc
    _ = 4*b * ∑ _ : X, R := by rw [sum_const,card_univ,smul_eq_mul]; dsimp [R]; ring
    _ ≤ 4*b * ∑ x : X, potential F (x::P) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun x _ => greedy full F P x)
    _ ≤ _ := sum_growth thin P

theorem iterate (k : ℕ) :
    (4*b)^k * potential F (run xs F k) ≤ (4*b+1)^k * F.card := by
  induction k with
  | zero => rw [run,empty,pow_zero,pow_zero]
  | succ k ih =>
    rw [run,pow_succ,pow_succ' (4*b+1),mul_assoc,mul_assoc (4*b+1)]
    refine (Nat.mul_le_mul_left _ (step full thin _)).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ ih

end QIso.Sampler


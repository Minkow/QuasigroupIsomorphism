import Quasigroup.SamplerSelect

/-! After q blocks the strict cutoff applies even when the desired agreement is exactly at threshold. -/
set_option autoImplicit false
namespace QIso.Sampler
open Finset
universe u v w t
variable {X : Type u} [DecidableEq X]
  [Zero X] {xs : List X} {F : Finset (Finset X)} {b : ℕ}

def sample (b : ℕ) (xs : List X) (F : Finset (Finset X)) :=
  run xs F (2*b*bits F.card)

theorem size (b : ℕ) (xs : List X) (F : Finset (Finset X)) :
    (sample b xs F).length = 2*b*bits F.card := length_run _ _ _

variable [Fintype X] (hb : 0 < b) (full : ∀ x, x ∈ xs) (thin : Thin b F)
include hb full thin

theorem bound :
    potential F (sample b xs F) ≤ 2^bits F.card * F.card := by
  let q := bits F.card
  apply Nat.le_of_mul_le_mul_left (c := (4*b)^(2*b*q)) _ (Nat.pow_pos (by omega))
  refine (iterate full thin (2*b*q)).trans ?_
  refine (Nat.mul_le_mul_right _ (block_iterate (q := q) hb)).trans ?_
  rw [mul_comm (2^q),mul_assoc]

theorem rare {S : Finset X} (hS : S ∈ F) :
    hits S (sample b xs F) < 2*bits F.card := by
  have h : 2^hits S (sample b xs F) ≤ potential F (sample b xs F) :=
    single_le_sum (f := fun T => (2:ℕ)^hits T (sample b xs F)) (fun _ _ => Nat.zero_le _) hS
  have z := (h.trans (bound hb full thin)).trans_lt
    (Nat.mul_lt_mul_of_pos_left (ceiling F.card) (Nat.pow_pos (by decide)))
  rw [← pow_add,← two_mul] at z
  exact lt_of_not_ge (fun e => z.not_ge (Nat.pow_le_pow_right (by decide) e))

end QIso.Sampler


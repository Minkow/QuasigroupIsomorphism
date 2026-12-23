import Quasigroup.SummandGrowth

/-! Two named translations per bit of density loss suffice to cover at least half of the ambient group. A partial graph is sufficient for the grid lemma. -/
set_option autoImplicit false
namespace QIso.Summands
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) (S : Finset X) (L : List X) {W l d p s r k j : ℕ}

variable (xs : List X) (all : ∀ x, x ∈ xs)

def plan : ℕ → List X
  | 0 => []
  | i+1 =>
    let rest := plan i
    grow (plus S (sums rest)) xs :: rest

def level (i : ℕ) := plus S (sums (plan S xs i))

omit [Fintype X] in
theorem length (i : ℕ) : (plan S xs i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [plan,ih]

omit [Fintype X] in
theorem next (i : ℕ) :
    level S xs (i+1) = twice (level S xs i) (grow (level S xs i) xs) := by
  simp only [level,plan,cons]

omit [Fintype X] in
theorem mono (i : ℕ) : (level S xs i).card ≤ (level S xs (i+1)).card := by
  rw [next]
  exact card_le_card subset_union_left

include all
theorem progress (i : ℕ) (e : 2*(level S xs i).card ≤ Fintype.card X) :
    3*(level S xs i).card ≤ 2*(level S xs (i+1)).card := by
  rw [next]
  exact change _ _ all e

theorem alternative (i : ℕ) :
    Fintype.card X ≤ 2*(level S xs (2*i)).card ∨
      2^i*S.card ≤ (level S xs (2*i)).card := by
  induction i with
  | zero => exact Or.inr (by simp [level,plan,empty])
  | succ i ih =>
    rw [Nat.mul_succ,pow_succ',mul_assoc]
    have p := mono S xs (2*i)
    have q := mono S xs (2*i+1)
    rw [show 2*i+1+1=2*i+2 by omega] at q
    by_cases y : Fintype.card X ≤ 2*(level S xs (2*i+2)).card
    · exact Or.inl y
    have f := progress S xs all (2*i) (by omega)
    have g := progress S xs all (2*i+1) (by omega)
    rw [show 2*i+1+1=2*i+2 by omega] at g
    exact Or.inr (by omega)

theorem covered (e : Fintype.card X ≤ 2^k*S.card) :
    Fintype.card X ≤ 2*(level S xs (2*k)).card := by
  rcases alternative S xs all k with u|u <;> omega

end QIso.Summands


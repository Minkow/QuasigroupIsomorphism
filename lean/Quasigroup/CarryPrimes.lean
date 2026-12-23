import Quasigroup.CarryMatrix

/-! The prime product removes all repeated primes before taking its logarithm. A separate sum controls dimensions with those repetitions retained. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
open Entropy.Window
variable (l : List Axis.{u})

def primes := (l.map Axis.p).toFinset
def conductor := ∏ p ∈ primes l, p

theorem conductor_pos : 0 < conductor l := by
  unfold conductor
  refine prod_pos fun p h => ?_
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact a.prime.pos

theorem distinct : Real.logb 2 (conductor l) ≤ fields l := by
  induction l with
  | nil => simp [fields,conductor,primes]
  | cons a l ih =>
    have e : primes (a::l) = insert a.p (primes l) := by simp [primes]
    change Real.logb 2 (↑(∏ p ∈ primes (a::l), p) : ℝ) ≤ Real.logb 2 a.p + fields l
    rw [e]
    by_cases m : a.p ∈ primes l
    · rw [insert_eq_of_mem m]
      exact ih.trans (le_add_of_nonneg_left (zero_le_one.trans a.log_prime))
    rw [prod_insert m,Nat.cast_mul,Real.logb_mul
      (Nat.cast_pos.mpr a.prime.pos).ne' (Nat.cast_pos.mpr (show 0 < ∏ p ∈ primes l, p from conductor_pos l)).ne']
    exact add_le_add le_rfl ih

end QIso.Carry


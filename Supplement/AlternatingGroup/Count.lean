import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# The size of an order-three class

For k disjoint three-cycles on n letters the denominator in the type
count is (n-3k)! 3^k k!. Comparing it with 3(n-3)! singles out the
exceptional possibility k = 2, n = 6. We will not assume that an
automorphism fixes either of the two classes in this degree.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.AltAction
open Equiv Perm Subgroup Finset
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {a b : I}

open Nat

def denom (n k : ℕ) := (n-3*k).factorial * 3^k * k.factorial

theorem grow {k : ℕ} (h : 3 ≤ k) : 3^k * k.factorial < (3*k-3).factorial * 3 := by
  induction k, h using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k h ih =>
    have cmp : 3 * (k+1) ≤ (3*k-2) * (3*k-1) * (3*k) := by
      calc
        _ ≤ (3*k-2) * 3 * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    calc
      _ = 3^k * k.factorial * (3*(k+1)) := by rw [pow_succ,Nat.factorial_succ]; ac_rfl
      _ < (3*k-3).factorial * 3 * (3*(k+1)) :=
        Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ ≤ _ := by
        apply le_trans (Nat.mul_le_mul_left _ cmp)
        rw [show 3*(k+1)-3 = (3*k-3)+1+1+1 by omega, Nat.factorial_succ,
          Nat.factorial_succ,Nat.factorial_succ,
          show 3*k-3+1+1+1 = 3*k by omega,show 3*k-3+1+1 = 3*k-1 by omega,
          show 3*k-3+1 = 3*k-2 by omega]
        exact le_of_eq (by ac_rfl)

theorem compare_large {n k : ℕ} (h : 3 ≤ k) (m : 3*k ≤ n) :
    denom n k < denom n 1 := by
  unfold denom
  rw [mul_assoc, mul_one, pow_one, Nat.factorial_one, mul_one]
  calc
    _ < (n-3*k).factorial * ((3*k-3).factorial * 3) :=
      Nat.mul_lt_mul_of_pos_left (grow h) (Nat.factorial_pos _)
    _ ≤ _ := by
      rw [←mul_assoc]
      have f := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add
        (n-3*k) (3*k-3))
      rw [show n-3*k+(3*k-3) = n-3 by omega] at f
      exact Nat.mul_le_mul_right _ f

theorem compare_two {n : ℕ} (h : 7 ≤ n) : denom n 2 < denom n 1 := by
  have c : 3^2 * (2:ℕ).factorial < 3 * 2 * 4 * 3 := by norm_num [Nat.factorial]
  have b : 3 * 2 * 4 * 3 ≤ (n-6+1+1) * (n-6+1) * (n-6+1+1+1) * 3 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  change (n-6).factorial * 3^2 * (2:ℕ).factorial < (n-3).factorial * 3 * 1
  rw [mul_assoc,mul_one,show n-3 = n-6+1+1+1 by omega,Nat.factorial_succ (n-6+1+1),
    Nat.factorial_succ (n-6+1),Nat.factorial_succ (n-6)]
  apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (c.trans_le b) (Nat.factorial_pos _))
  ac_rfl

def block (I : Type u) [Fintype I] [DecidableEq I] (k : ℕ) : Finset (alternatingGroup I) :=
  {g : alternatingGroup I | g.val.cycleType = Multiset.replicate k 3}

theorem count_eq {k : ℕ} (hk : 0 < k) (m : 3*k ≤ Fintype.card I) :
    (block I k).card * denom (Fintype.card I) k = (Fintype.card I).factorial := by
  have h := AlternatingGroup.card_of_cycleType_mul_eq I (Multiset.replicate k 3)
  have b : Even (3*k+k) := ⟨2*k,by omega⟩
  simp only [Multiset.sum_replicate,smul_eq_mul,mul_comm k 3,Multiset.prod_replicate,
    Multiset.toFinset_replicate,if_neg hk.ne',Finset.prod_singleton,Multiset.count_replicate_self,
    Multiset.card_replicate] at h
  have ok : ∀ a ∈ Multiset.replicate k 3, 2 ≤ a := by
    intro x hx
    rw [(Multiset.mem_replicate.mp hx).2]
    decide
  rw [if_pos ⟨⟨m,ok⟩,b⟩] at h
  exact h

end QIso.Supplement.AltAction

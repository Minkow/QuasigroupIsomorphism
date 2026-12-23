import Quasigroup.ClassLevels

/-! Count the large terms by exact order identities. The threshold
p^(r^2) ≤ |L_i|^10 includes equality. No real logarithm is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {p r : ℕ}

def heavy (H : Subgroup G) [H.Normal] (p r n : ℕ) :=
  (Finset.Ioc 0 n).filter fun i => p^(r^2) ≤ (Nat.card (piece H i))^10

theorem charged :
    i ∈ heavy H p r n ↔ (0 < i ∧ i ≤ n) ∧ p^(r^2) ≤ (Nat.card (piece H i))^10 := by
  simp [heavy]

theorem append (H : Subgroup G) [H.Normal] (p r n : ℕ) :
    heavy H p r (n+1) = if p^(r^2) ≤ (Nat.card (piece H (n+1)))^10 then
      insert (n+1) (heavy H p r n) else heavy H p r n := by
  ext j
  by_cases eq : j = n+1
  · subst j
    simp [charged]
    split <;> simp_all [charged]
  split <;> simp only [charged,Finset.mem_insert,eq,false_or] <;> omega

variable [Finite G]

theorem mass (H : Subgroup G) [H.Normal] (p r n : ℕ) :
    p^(r^2*(heavy H p r n).card) * (Nat.card (level H (n+1)))^10 ≤ (Nat.card H)^10 := by
  induction n with
  | zero => simp [heavy,level]
  | succ n ih =>
    rw [order H (n+1),mul_pow,←mul_assoc] at ih
    rw [append]
    apply le_trans _ ih
    apply Nat.mul_le_mul_right
    split
    · rename_i h
      rw [Finset.card_insert_of_notMem (by simp [charged]),Nat.mul_succ,pow_add]
      exact Nat.mul_le_mul_left _ h
    have h : 0 < Nat.card (piece H (n+1)) := Nat.card_pos
    exact Nat.le_mul_of_pos_right _ (pow_pos h _)

theorem count {w : ℕ} (size : Nat.card H ≤ 2^w) (base : 2 ≤ p) (n r : ℕ) :
    r^2*(heavy H p r n).card ≤ w*10 := by
  have q : 0 < (Nat.card (level H (n+1)))^10 := pow_pos Nat.card_pos _
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul 2 w 10]
  exact (Nat.pow_le_pow_left base _).trans ((Nat.le_mul_of_pos_right _ q).trans
    ((mass H p r n).trans (Nat.pow_le_pow_left size 10)))

end QIso.Weighted

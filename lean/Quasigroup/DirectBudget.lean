import Quasigroup.TensorBudget

/-! Charge each child by its rectangular area and the fourth power
of its two slot sizes. A strict inequality on at least one side pays for
the parent itself. Empty slots have unit area in this convention. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Tensor.Direct
variable {p a b c t i j m : ℕ}

def weight (a b : ℕ) := max 1 a * max 1 b
def budget (p a b : ℕ) := weight a b * p^(4*(a+b))

theorem positive (hp : 2 ≤ p) (a b : ℕ) : 1 ≤ budget p a b :=
  Nat.mul_pos (Nat.mul_pos (le_max_left 1 a) (le_max_left 1 b))
    (Nat.pow_pos (show 0 < p by omega))

theorem swap (p a b : ℕ) : budget p b a = budget p a b := by
  rw [budget,budget,weight,weight,mul_comm (max 1 b),add_comm b a]

theorem cap (hp : 2 ≤ p) (l : a ≤ m) (r : b ≤ m) :
    budget p a b ≤ (max 1 m)^2*p^(8*m) := by
  unfold budget weight
  rw [pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul (max_le_max_left _ l) (max_le_max_left _ r))
    (Nat.pow_le_pow_right (by omega) (by omega))

def charge (p a b c : ℕ) := weight c b * p^(4*(a+b))

theorem honest (hp : 2 ≤ p) (h : Budget.Cut p a c t) (small : t ≤ p^a) :
    t * budget p c b ≤ charge p a b c := by
  rw [budget,charge,mul_left_comm]
  apply Nat.mul_le_mul_left
  rcases h.2 with f | f
  · apply (Nat.mul_le_mul_right _ f).trans
    rw [one_mul]
    exact Nat.pow_le_pow_right (by omega) (by have := h.1; omega)
  apply (Nat.mul_le_mul_right _ small).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by omega) (by have := f.2; omega)

theorem strict (hp : 2 ≤ p) (small : t ≤ p^a) (room : 4*c < 3*a) :
    t * budget p c b < charge p a b c := by
  rw [budget,charge,mul_left_comm]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.mul_pos (le_max_left 1 c) (le_max_left 1 b))
  apply (Nat.mul_le_mul_right _ small).trans_lt
  rw [←pow_add]
  exact (Nat.pow_lt_pow_iff_right (show 1 < p by omega)).mpr (by omega)

theorem combine (hp : 2 ≤ p) (u : Budget.Cut p a i t) (v : Budget.Cut p a j t)
    (small : t ≤ p^a) (sum : i+j = a) :
    1+t*(budget p i b+budget p j b) ≤ budget p a b := by
  have pos := u.1
  have pos' := v.1
  have e : charge p a b i + charge p a b j = budget p a b := by
    rw [charge,charge,budget,←add_mul,weight,weight,weight,←add_mul,
      max_eq_right (show 1 ≤ i by omega),max_eq_right (show 1 ≤ j by omega),sum,
      max_eq_right (show 1 ≤ a by omega)]
  rw [mul_add,add_comm 1,←e]
  apply Nat.succ_le_of_lt
  by_cases h : 4*i < 3*a
  · exact Nat.add_lt_add_of_lt_of_le (strict hp small h) (honest hp v small)
  exact Nat.add_lt_add_of_le_of_lt (honest hp u small) (strict hp small (by omega))

end QIso.Tensor.Direct

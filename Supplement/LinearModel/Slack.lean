import Supplement.LinearModel.Margins

/-!
# Integer bounds at the Witt index

For ambient dimension n put m = floor((n-3)/2). Then n ≤ 2m+4
and the square of the isometry group has order at most q^budget.
All estimates below apply starting at m = 16.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.LinearModel.Levi
variable {q m d : ℕ}

def budget (m : ℕ) := (2*m+4)*(2*m+5)

theorem pairs (n : ℕ) : 2 * n.choose 2 + n = n^2 := by
  have z := Nat.descFactorial_eq_factorial_mul_choose n 2
  rw [Nat.factorial_two,Nat.descFactorial_succ,Nat.descFactorial_one] at z
  by_cases e : n = 0
  · subst n; simp
  rw [←z]
  nlinarith [show n-1+1 = n by omega]

theorem rectangle (h : 16 ≤ m) : budget m ≤ (m-m/2)*(m/2)*36 := by
  unfold budget
  nlinarith [Nat.mul_le_mul (show 2*m+5 ≤ 6*(m-m/2) by omega)
    (show 2*m+5 ≤ 6*(m/2) by omega)]

theorem split (h : 16 ≤ m) :
    budget m ≤ ((m-3).choose 2 + (m-3))*15 ∧ budget m ≤ (m-3).choose 2 * 18 := by
  have a : m-3+3 = m := by omega
  have b := pairs (m-3)
  unfold budget
  rw [←a]
  simp only [Nat.add_sub_cancel]
  constructor <;> nlinarith [show 13 ≤ m-3 by omega]

theorem cubic (h : 16 ≤ m) :
    budget m ≤ ((m/2).choose 2 + 2*(m/2))*36 ∧
    budget m ≤ 2*((m/2-1).choose 2)*36 := by
  let r := m/2
  have a : 8 ≤ r := by unfold r; omega
  have z : budget m ≤ (4*r+6)*(4*r+7) := by
    unfold budget
    exact Nat.mul_le_mul (by unfold r; omega) (by unfold r; omega)
  have b := pairs r
  have c := pairs (r-1)
  have d : r-1+1 = r := by omega
  constructor
  · exact z.trans (by change _ ≤ (r.choose 2 + 2*r)*36; nlinarith)
  exact z.trans (by
    change _ ≤ 2*((r-1).choose 2)*36
    nlinarith [congrArg (fun x : ℕ => x^2) d])

theorem units (h : 5 ≤ q) : q ^ 5 ≤ (q-1) ^ 6 := by
  have a := Nat.pow_le_pow_left (show 4*q ≤ 5*(q-1) by omega) 5
  rw [mul_pow,mul_pow] at a
  have b : 5^5 ≤ 4^5*(q-1) := by norm_num; omega
  apply le_of_mul_le_mul_left _ (by decide : (0:ℕ) < 4^5)
  exact a.trans (by rw [pow_succ' (q-1) 5,←mul_assoc]; exact Nat.mul_le_mul_right _ b)

theorem large_field (h : 16 ≤ m) (hq : 5 ≤ q)
    (lower : (q-1)^((m-3).choose 2 + (m-3)) ≤ d^2) : q^budget m ≤ d^36 := by
  let s := (m-3).choose 2 + (m-3)
  have b : (q^5)^s ≤ (d^2)^6 := by
    apply (Nat.pow_le_pow_left (units hq) _).trans
    rw [←pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left lower 6
  have u := Nat.pow_le_pow_left b 3
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,
    show 5*(s*3) = s*15 by ring] at u
  exact (Nat.pow_le_pow_right (by omega : 0 < q) (split h).1).trans u

theorem small_field (h : 16 ≤ m) (b : q ≤ 4)
    (lower : 2 ^ (m-3).choose 2 ≤ d) : q^budget m ≤ d^36 := by
  have a := Nat.pow_le_pow_left lower 36
  rw [←pow_mul] at a
  apply (Nat.pow_le_pow_left b _).trans
  rw [show (4:ℕ) = 2^2 by decide,←pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (show 2*budget m ≤ (m-3).choose 2*36 by
    have := (split h).2; omega)).trans a

end QIso.Supplement.LinearModel.Levi

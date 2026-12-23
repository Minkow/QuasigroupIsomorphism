import Quasigroup.SignedDimensions

/-! Uniform ceilings for at most two factors. The exponent 68 pays
for both full restrictions, including the cost of imposing the quadratic form. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Module Congruence Parabolic
universe u v w t l r m i j
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Module (ZMod p) K] [Finite K]
  {I : Type v} [Fintype I] {C : Set I} {m n h a b : ℕ}

variable {K' : Type w} [Field K'] [Module (ZMod p) K'] [Finite K']
  {I' : Type t} [Fintype I'] {C' : Set I'}

def limit (p m : ℕ) := p^(68*m)

theorem small_power (bound : halfRank p I K ≤ m) (a : ℕ) (k : a ≤ 17) :
    Nat.card (V I K)^a ≤ p^(34*m) := by
  rw [signed_card (p := p),←pow_mul]
  apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 bound) k).trans (by omega)

theorem pay (bound : halfRank p I K ≤ m) (a : ℕ) (k : a ≤ 17) :
    Nat.card (V I K)^a ≤ limit p m :=
  (small_power bound a k).trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))

omit [Fact p.Prime] in
theorem pay_field (m : ℕ) (pos : 0 < m) : p ≤ limit p m := by
  unfold limit
  exact Nat.le_self_pow (by omega) _

theorem pay_two (u : halfRank p I K ≤ m) (v : halfRank p I' K' ≤ m) (a : ℕ) (k : a ≤ 17) :
    Nat.card (V I K)^a * Nat.card (V I' K')^a ≤ limit p m := by
  apply (Nat.mul_le_mul (small_power u a k) (small_power v a k)).trans
  rw [←pow_add,limit,show 34*m+34*m = 68*m by omega]

theorem two_width (u : halfRank p I K ≤ m) (v : halfRank p I' K' ≤ m) :
    finrank (ZMod p) (Block I K × Block I' K') ≤ 8*m := by
  letI : FiniteDimensional (ZMod p) (Block I K) := Module.Finite.of_finite
  letI : FiniteDimensional (ZMod p) (Block I' K') := Module.Finite.of_finite
  rw [finrank_prod,block_rank,block_rank]
  omega

theorem static_budget (u : 0 < m) (a b : ℕ) (x : a ≤ 3*m) (y : b ≤ 3*m) :
    a+b+1 ≤ (8*m)^2 := by
  exact (show a+b+1 ≤ 8*m by omega).trans (Nat.le_self_pow (by decide) _)

end QIso.Signed

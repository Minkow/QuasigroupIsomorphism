import Quasigroup.DeletedSearch

/-! The size test supplies enough letters. A constant of twenty
suffices for this implication alone. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicScan.Deleted
open Module Gluing Short
universe u v w r
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] {I : Type w} [Fintype I]

theorem enough {p a b m n : ℕ} (prime : 2 ≤ p) (pos : 0 < a) (dim : a ≤ m)
    (letters : b ≤ a+2) (high : p^(20*m) < n) (order : n ≤ p^(5*a)*b.factorial) :
    12*p ≤ b := by
  by_contra! low
  have k : 12 ≤ p^4 := le_trans (by decide : 12 ≤ 2^4) (Nat.pow_le_pow_left prime _)
  have d : b ≤ p^5 := low.le.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right p k)
  have t := (Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left d b)
  have u := order.trans (Nat.mul_le_mul_left (p^(5*a)) t)
  rw [← pow_mul,← pow_add] at u
  exact (not_lt_of_ge (u.trans (Nat.pow_le_pow_right (by omega) (show 5*a + 5*b ≤ 20*m by omega)))) high

variable [DecidableEq V] [Fintype V] {Q : Space p I →ₗ[ZMod p] V}
theorem large (S : List G) (model : Model (groupOf S) Q) [Nonempty I]
    {a m n : ℕ} (size : finrank (ZMod p) V = a) (positive : 0 < a) (dim : a ≤ m)
    (high : p^(20*m) < n) (order : n ≤ p^(5*a)*(Fintype.card I).factorial)
    {L : List V} (all : ∀ x, x ∈ L) :
    (search S L).isSome = true := by
  have t := (ambient model).1
  rw [size] at t
  exact success S model (enough (Fact.out : p.Prime).two_le positive dim t high order) all

end QIso.CyclicScan.Deleted

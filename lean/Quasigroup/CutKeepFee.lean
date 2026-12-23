import Quasigroup.CutKeep

/-! An exact accounting lemma with a reserve on every retained slot. Each slot is charged once, even when a subsequent cut uses the whole reserve. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable {I : Type w} [Fintype I] (X : I → Type u) [∀ i, Group (X i)]
namespace Section
variable (J : Finset I)

theorem keep_fee [∀ i, Finite (X i)] {p : ℕ}
    (a : I → ℕ) (k : ℕ) (fee : ∀ i ∉ J, Nat.card (X i) ≤ p^(k * a i)) :
    (keep X J).domain.index * p^(k * ∑ j : J, a j.val) ≤ p^(k * ∑ i, a i) := by
  rw [keep_cost,←Finset.sum_subtype J (fun i => Iff.rfl) a,
    ←Finset.sum_add_sum_compl J a,mul_add,pow_add,mul_comm]
  apply Nat.mul_le_mul_left
  rw [Finset.mul_sum,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun i h => fee i (Finset.mem_compl.mp h))

end Section

end QIso.Cut


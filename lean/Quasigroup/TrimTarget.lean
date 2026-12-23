import Quasigroup.TrimChoose
import Quasigroup.IsolationNatural

/-! Identify the elementary factor with the conventional split group and check the separation threshold using the original retained rank. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Module Subgroup Matrix Cut Parabolic Hyperbolic
universe u v w z
variable {K : Type u} [Field K] {X : Type u} [AddCommGroup X] [Module K X]
set_option maxHeartbeats 620000

namespace Axes
open Isolation
variable {p l a n : ℕ}

theorem name {s₀ : Shape K} (s : Standard s₀) (r : 18 ≤ n) [Finite K] :
    (elementaryGroup s₀ (Fin n) = Sp K (Fin n) ∧ (2:K) ≠ 0) ∨
    elementaryGroup s₀ (Fin n) = OmegaPlus K (Fin n) ∨
    (∃ σ : K ≃+* K, ∃ e : Function.Involutive σ,
      (∃ z, σ z ≠ z) ∧ elementaryGroup s₀ (Fin n) = SU (Fin n) σ e) := by
  have many : 18 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  rcases s with ⟨o,h⟩|h|⟨t,d⟩
  · rw [h]
    exact Or.inl ⟨(symplectic o _).symm,o⟩
  · rw [h]
    exact Or.inr (Or.inl (orthogonal K many).symm)
  · refine Or.inr (Or.inr ⟨s₀.σ,s₀.invol,t,?_⟩)
    exact (congrArg (fun a => elementaryGroup a (Fin n)) (hermitian d)).trans
      (special_unitary _ t many).symm

variable (A : Axes K X)

theorem deep (r : 43 ≤ finrank K X) : 18 ≤ A.rank := by
  obtain ⟨u,_,_,_,t⟩ := A.sizes
  omega

theorem targets [CharP K p] (r : 43 ≤ finrank K X)
    (cost : a^8 < 2^(A.rank-2)) : Target A.group p a := by
  have d := A.deep r
  cases A with
  | linear e =>
    exact Isolation.linear K (by rw [Fintype.card_fin]; exact le_trans (by decide : 9 ≤ 18) d)
      (by rw [Fintype.card_fin]; exact cost)
  | split O _ C =>
    exact Isolation.split O.s (by rw [Fintype.card_fin]; exact lt_of_lt_of_le (by decide : 4 < 18) d)
      (by rw [Fintype.card_fin]; exact cost)

theorem uniform [CharP K p] (r : 43 ≤ l) (big : l ≤ finrank K X)
    (cost : a^8 < 2^((l-14)/2)) : Target A.group p a := by
  have w := A.sizes.2.2.2.2
  exact A.targets (r.trans big) (cost.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

end Axes

end QIso.Trim


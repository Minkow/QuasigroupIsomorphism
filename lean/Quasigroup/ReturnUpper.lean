import Quasigroup.ReturnIncidences

/-! Bound the contribution of disputed words by their total missing mass. The recorded part uses only the energy of the entire set of sums. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Returns
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [Fintype X]
  (A : Finset X) (f g : X → ℝ)

theorem square_error {a b t c : ℝ} (h : a ≤ t) (q : 0 ≤ b) (p : b ≤ a) (v : b ≤ c) :
    a^2 ≤ c^2 + 2*t*(a-b) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr (add_le_add h (p.trans h))) (sub_nonneg.mpr p),
    pow_le_pow_left₀ q v 2]

theorem upper {B C : Finset X} (s : ℕ) {D : ℝ}
    (v : B ⊆ C) (z : 0 ≤ D) (small : ∀ x, f x ≤ D * ind C x)
    (q : ∀ x, 0 ≤ f x) (p : ∀ x, f x ≤ raw A s x) :
    normSq (steps A (ind B) s) ≤
      D^2 * power C + 2*num A^s*num B*(num A^s - ∑ x, f x) := by
  let r := raw A s
  let h := push C (ind C)
  have u (x : X) :
      push B r x ^ 2 ≤ D^2 * (h x)^2 + 2*num A^s*(push B r x - push B f x) := by
    rw [← mul_pow]
    exact square_error (raw_cap A B s x) (sum_nonneg fun _ _ => q _)
      (sum_le_sum (s := B) fun b _ => p (x-b)) (dominate f v z small x)
  rw [← shift,normSq]
  refine (sum_le_sum (s := univ) (fun x _ => u x)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,
    push_sum,push_sum,show ∑ x, h x ^ 2 = power C from square_counts C,
    show ∑ x, r x = num A^s from raw_mass A s]
  ring

end QIso.Returns


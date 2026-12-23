import Quasigroup.ReturnCancel

/-! A quantitative exclusion of many popular sums. Only the energy error pays for restricting to the rows kept. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Returns
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [Fintype X]
  (A : Finset X) (f g : X → ℝ)

theorem conflict {M n u h L D τ α ε : ℝ}
    (m : 0 < M) (p : 0 < n) (q : 0 ≤ u)
    (nx : n ≤ M) (nu : L*n ≤ 2*u)
    (a : 0 ≤ α) (g : 0 ≤ τ)
    (price : 4*D^2*τ < α*L) (cost : 4*ε ≤ α)
    (e : h ≤ ε*M)
    (r : α*M^2*u ≤ D^2*(τ*n^3)+2*M*u*h) : False := by
  have v : D^2*(τ*n^3) < α*M^2*u/2 := calc
    _ ≤ D^2*τ*M^2*n := by
      rw [mul_assoc _ (M^2),show n^3=n^2*n by ring,← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le nx 2) p.le) (by positivity)
    _ < α*L/4*M^2*n := by
      exact (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right (by linarith : D^2*τ < α*L/4) (sq_pos_of_pos m)) p)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left nu (mul_nonneg a (sq_nonneg M))]
  have b : 2*M*u*h ≤ α*M^2*u/2 := by
    have t := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*M*u by positivity)
    linarith [mul_le_mul_of_nonneg_left cost (show 0 ≤ M^2*u by positivity)]
  linarith

def decay (b : ℝ) (s : ℕ) := (b/2)^(2*s)
theorem decay_eq (b M : ℝ) (s : ℕ) :
    ((b*M/2)^2)^s = decay b s * (M^s)^2 := by
  rw [decay,show b*M/2=b/2*M by ring,← pow_mul,mul_pow,← pow_mul,Nat.mul_comm s]

theorem decay_pos (b : ℝ) (s : ℕ) : 0 ≤ decay b s := by
  rw [decay,pow_mul]
  positivity

theorem exclude {B C T : Finset X} {L b D τ ε : ℝ} {s : ℕ}
    (live : A.Nonempty) (size : B.Nonempty) (capB : num B ≤ num A^s)
    (l : 0 < L) (k : 0 ≤ b) (z : 0 ≤ D) (g : 0 ≤ τ)
    (price : 4*D^2*τ < decay b s * L) (cost : 4*ε ≤ decay b s)
    (low : power B ≤ τ*num B^3)
    (small : ∀ x, f x ≤ D*ind B x) (q : ∀ x, 0 ≤ f x)
    (p : ∀ x, f x ≤ raw A s x) (e : num A^s - ∑ x, f x ≤ ε*num A^s)
    (v : C ⊆ B) (keep : hits A B T ≤ 2*hits A C T)
    (cols : num T*(b*num A) ≤ hits A B T)
    (rows : num C*(b*num A) ≤ hits A B T) :
    hits A B T < L*num B*num A := by
  by_contra! heavy
  have posA := num_pos.mpr live
  have posB := num_pos.mpr size
  have enough := enough_rows A B T live heavy keep
  have one := cancel A B T k (lt_of_lt_of_le (by positivity) heavy) keep cols rows
  have t := lower A _ (sq_nonneg _) one s
  rw [decay_eq,norm_ind] at t
  exact conflict (pow_pos posA _) posB (num_zero _) capB enough
    (decay_pos _ _) g price cost e (t.trans ((upper A f s v z small q p).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left low (sq_nonneg _)) _)))

end QIso.Returns


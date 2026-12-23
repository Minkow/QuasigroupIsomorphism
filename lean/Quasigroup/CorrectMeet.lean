import Quasigroup.CorrectOmit

/-! Two short phase lists have a primitive address at which both take their value at the origin. The phases may have constants. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]


def Long (n r k : ℕ) := n^(2*(k+k))*n < 2^r

theorem strict (u : Long n r k) :
    n^(2*(k+k))*(lost n r).card < Fintype.card (Address n r) := by
  apply lt_of_mul_lt_mul_left (a := 2^r) _ (Nat.zero_le _)
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ volume).trans_lt ?_
  rw [← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right u Fintype.card_pos

omit [NeZero n] in
theorem exp (a : Address n r) : n • a = 0 := by
  funext i
  simp only [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Pi.zero_apply]

theorem meet (sq : Squarefree n) (u : Long n r k)
    {q s : Fin k → Address n r → ZMod n}
    (v : ∀ i, Degree 2 (q i)) (w : ∀ i, Degree 2 (s i)) :
    ∃ a, Primitive a ∧ (∀ i, q i a = q i 0) ∧ ∀ i, s i a = s i 0 := by
  have b : ∀ i, Degree 2 (Sum.elim q s i) := by
    rintro (i|i)
    · exact v _
    exact w _
  have e := squarefree sq exp _ 0 b
  rw [Fintype.card_sum,Fintype.card_fin] at e
  by_contra h
  apply (strict u).not_ge
  refine e.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro a j
  have p := mem_fibre.mp j
  exact mem_filter.mpr ⟨mem_univ _,fun y => h ⟨a,y,fun i => p (.inl i),fun i => p (.inr i)⟩⟩

end QIso.Correct


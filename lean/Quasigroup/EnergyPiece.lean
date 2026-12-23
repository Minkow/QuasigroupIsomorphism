import Quasigroup.EnergyDifferences

/-! A one-point construction of the small-doubling piece, with absolute constants. The ambient group need not have bounded exponent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] [Fintype A]
  (S : Finset A)

variable (r : ℝ)

def piece (y : A) :=
  core S (popularSums S r) (r^2*num S/32) (r*num S/8) y

theorem sub (y : A) : piece S r y ⊆ S := core_le _ _ _ _ _

theorem good (p : S.Nonempty) (q : 0 < r) (e : 2*r*num S^3 ≤ power S) :
    ∃ y ∈ S, 3*r*num S/4 ≤ num (piece S r y) :=
  threshold S (popularSums S r) p q (popularDense S p q.le e)

theorem doubling (p : S.Nonempty) (q : 0 < r) {y : A}
    (h : 3*r*num S/4 ≤ num (piece S r y)) :
    num (piece S r y - piece S r y) * r^10 ≤ 4096 * num (piece S r y) :=
  constants (num_pos.mpr p) (num_zero _) (num_zero _) q (popularSize S p) h
    (packing S (popularSums S r) _ _ y (div_nonneg (mul_nonneg (sq_nonneg _) (num_zero _)) (by norm_num)))

theorem bsg {δ : ℝ} (p : S.Nonempty) (q : 0 < δ) (e : δ*num S^3 ≤ power S) :
    ∃ y ∈ S, let C := piece S (δ/2) y
      C ⊆ S ∧ 3*δ*num S/8 ≤ num C ∧
        num (C-C) ≤ 4096*(2/δ)^10 * num C := by
  have q' := half_pos q
  obtain ⟨y,t,h⟩ := good S _ p q' (by linarith only [e])
  refine ⟨y,t,sub _ _ _,by linarith only [h],?_⟩
  have a := doubling S _ p q' h
  apply le_of_mul_le_mul_right _ (pow_pos q' 10)
  refine a.trans_eq ?_
  field_simp

end QIso.Energy


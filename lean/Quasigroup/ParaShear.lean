import Quasigroup.ParaFrame

/-! The action of each elementary matrix on the second half follows by
testing the pairing against the first half. This fixes the sign and the involution. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

theorem half_axis (s : Shape K) (x : I → K) (i : I) (z : K) :
    s.half x (Pi.single i z) = x i * s.σ z := by
  have e : s.σ ∘ (Pi.single i z : I → K) = Pi.single i (s.σ z) := by
    funext j
    rcases eq_or_ne j i with rfl|ne
    · simp
    simp [Pi.single_eq_of_ne ne]
  rw [Shape.half,e,dotProduct_single]

theorem axis_move (s : Shape K) (k i : I) (t : K) (x y : I → K) :
    s.half x (Side.neg.vec s k i t y) = s.half (Side.pos.vec s k i (-t) x) y := by
  simp only [vec_apply,dst,src,coeff,s.add_half,s.half_add,half_axis,map_mul,map_neg,s.invol]
  unfold Shape.half
  rw [single_dotProduct,Function.comp_apply]
  ring

theorem move_inv (ki : k ≠ i) (t : K) :
    (BlockTest.move K ki t)⁻¹ = BlockTest.move K ki (-t) := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  change transvection k i (-t) * transvection k i t = 1
  rw [transvection_mul_transvection_same k i ki,neg_add_cancel,transvection_zero]

namespace Frame
variable (B : Frame (I := I) s G)

theorem root (ki : k ≠ i) (t : K) (v : V I K) :
    B.levi (BlockTest.move K ki t) • v = parallel s k i t v := by
  apply Prod.ext
  · rw [B.first]
    exact (Side.pos.vec_matrix s k i t v.1).symm
  apply ext_half (s := s)
  intro x
  rw [B.half,move_inv]
  change s.half _ _ = s.half x (Side.neg.vec s k i t v.2)
  rw [axis_move,Side.vec_matrix]
  rfl

theorem inverse_root (ki : k ≠ i) (t : K) (v : V I K) :
    (B.levi (BlockTest.move K ki t))⁻¹ • v = parallel s k i (-t) v := by
  rw [←map_inv,move_inv,B.root]

end Frame

end QIso.Parabolic

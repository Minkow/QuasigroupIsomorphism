import Quasigroup.ParaShear

/-! Conjugation by a shear acts on the parameter as Z ↦ A Z A†. After
normalization on the linear subgroup it acts linearly on cocycle values. -/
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

open Gluing
variable (s) in
theorem parallel_conjugates (ki : k ≠ i) (t : K) (Z : Matrix I I K) (v : V I K) :
    parallel s k i t (up Z (parallel s k i (-t) v)) = up (s.shift k i t Z) v := by
  have e (d : Side) (x : I → K) : d.vec s k i t (d.vec s k i (-t) x) = x := by
    simpa only [neg_neg] using d.inv s ki (-t) x
  apply Prod.ext
  · change Side.pos.vec s k i t (Side.pos.vec s k i (-t) v.1 +
      Z *ᵥ (Side.neg.vec s k i (-t) v.2)) = v.1 + (s.shift k i t Z) *ᵥ v.2
    rw [show ∀ x y, Side.pos.vec s k i t (x+y) =
      Side.pos.vec s k i t x + Side.pos.vec s k i t y from map_add _,e]
    simp only [Shape.shift,vec_matrix,dst,src,coeff,map_neg,neg_neg,mulVec_mulVec,Matrix.mul_assoc]
  exact e .neg v.2

namespace Frame
variable (B : Frame (I := I) s G)

theorem conjugates (ki : k ≠ i) (t : K) (Z : Matrix I I K)
    (a : s.Good Z) (b : s.Good (s.shift k i t Z)) :
    let g := B.levi (BlockTest.move K ki t)
    g * B.radical Z * g⁻¹ = B.radical (s.shift k i t Z) := by
  dsimp only
  apply B.faithful
  intro v
  rw [MulAction.mul_smul,MulAction.mul_smul,B.inverse_root,B.effect a,B.root,
    parallel_conjugates s ki,B.effect b]

variable {W : Type r} [AddCommGroup W] [DistribMulAction G W]
    (P : Patch G W) (zero : ∀ g, P.error (B.levi g) = 0)

include zero in
theorem equivariant (ki : k ≠ i) (t : K) (Z : Matrix I I K)
    (a : s.Good Z) (b : s.Good (s.shift k i t Z)) :
    P.error (B.radical (s.shift k i t Z)) =
      B.levi (BlockTest.move K ki t) • P.error (B.radical Z) := by
  rw [←B.conjugates ki t Z a b,P.cocycle,P.cocycle,P.inverse,zero,smul_zero,neg_zero,
    smul_zero,add_zero,zero_add]

end Frame

end QIso.Parabolic

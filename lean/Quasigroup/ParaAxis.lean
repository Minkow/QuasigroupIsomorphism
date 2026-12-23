import Quasigroup.ParaPerp

/-! The fixed plane can project to at most one coordinate in the second
half. The proof uses only one elementary movement and one upper parameter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w
variable {K : Type u} [Field K] {I : Type v}
  {G : Type w} [Group G] [DistribMulAction G (V I K)] {g h : G} {x y : V I K}

variable [DecidableEq I] [Fintype I] {a i j : I} {s : Shape K}
namespace Frame
variable (B : Frame (I := I) s G)

variable (f : ∀ t : thin G K a, t • point I K g = point I K g)

theorem pair_axis (s : Shape K) (ne : i ≠ a) (z : K) :
    s.pair i a 1 *ᵥ Pi.single a z = Pi.single i z := by
  rw [Shape.pair,add_mulVec,single_mulVec,single_mulVec,Pi.single_eq_same,
    Pi.single_eq_of_ne ne,one_mul,mul_zero]
  change (Pi.single i z : I → K) + Pi.single a 0 = _
  rw [Pi.single_zero,add_zero]

include B f

theorem outside (m : x ∈ plane I K g) (ne : i ≠ a) : x.2 i = 0 := by
  let w := B.levi (BlockTest.move K ne 1) • x - x
  have u : w ∈ plane I K g := (plane I K g).sub_mem (stable f (B.thin_move a ne) m) m
  have e : w.2 = Pi.single a (-x.2 i) := by
    change (B.levi (BlockTest.move K ne 1) • x).2 - x.2 = _
    rw [B.root]
    change Side.neg.vec s i a 1 x.2 - x.2 = _
    simp only [Side.vec_apply,Side.coeff,Side.dst,Side.src,map_one,neg_one_mul,add_sub_cancel_left]
  have t := B.upper_difference f (Shape.Good.entry (s := s) i a 1) u
  rw [e,pair_axis s ne] at t
  have d := B.perp t m
  rw [Shape.form,Shape.half_zero,mul_zero,sub_zero,Shape.half,single_dotProduct,
    Function.comp_apply,neg_mul,neg_eq_zero,mul_eq_zero] at d
  exact d.elim id (fun e => (map_eq_zero s.σ).mp e)

theorem axis (m : x ∈ plane I K g) : x.2 = Pi.single a (x.2 a) := by
  ext i
  rcases eq_or_ne i a with rfl|l
  · rw [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne l,B.outside f m l]

end Frame
end QIso.Parabolic

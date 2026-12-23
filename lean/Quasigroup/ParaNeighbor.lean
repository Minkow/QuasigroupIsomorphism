import Quasigroup.ParaAxis

/-! A second fixed plane requires the skew shape. Its vectors vanish
at the selected coordinate in the first half, including characteristic two. -/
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

variable [Finite K] (different : point I K g ≠ point I K (1 : G))

include B f different

theorem active : ∃ x ∈ plane I K g, x.2 a ≠ 0 := by
  obtain ⟨x,h,u⟩ := nonbase different
  refine ⟨x,h,fun t => u ?_⟩
  rw [B.axis f h,t,Pi.single_zero]

theorem skew : s.Skew := by
  obtain ⟨x,h,u⟩ := B.active f different
  intro z
  have m := B.upper_difference f (Shape.Good.entry (s := s) a a z) h
  rw [Shape.diagonal,single_mulVec] at m
  have c : (Pi.single a ((z+s.star z)*x.2 a), (0 : I → K)) ∈ plane I K g := m
  have e := B.perp c h
  rw [Shape.form,Shape.half_zero,mul_zero,sub_zero,Shape.half,single_dotProduct,
    Function.comp_apply] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right ((map_ne_zero s.σ).mpr u))).resolve_right u

variable (q : Quadratic (I := I) s G)
include q

theorem off_axis (m : x ∈ plane I K g) : x.1 a = 0 := by
  by_cases c : x.2 a = 0
  · obtain ⟨y,v,w⟩ := B.active f different
    have r : x.2 = 0 := by rw [B.axis f m,c,Pi.single_zero]
    have e := B.perp m v
    rw [Shape.form,r,Shape.half_zero,mul_zero,sub_zero,B.axis f v,half_axis] at e
    exact (mul_eq_zero.mp e).resolve_right ((map_ne_zero s.σ).mpr w)
  have l : singular x = 0 := by
    obtain ⟨z,rfl⟩ := plane_iff.mp m
    exact q (B.skew f different) _ _ (dotProduct_zero _)
  rw [singular,B.axis f m,dotProduct_single] at l
  exact (mul_eq_zero.mp l).resolve_right c

theorem unique_other (fh : ∀ t : thin G K a, t • point I K h = point I K h)
    (dh : point I K h ≠ point I K (1 : G)) : point I K g = point I K h := by
  apply equal_plane
  intro v l
  apply B.member
  intro w m
  rw [Shape.form,B.axis f l,B.axis fh m,half_axis,Shape.half,single_dotProduct,
    Function.comp_apply,B.off_axis f different q l,B.off_axis fh dh q m,map_zero,
    zero_mul,mul_zero,mul_zero,sub_zero]

end Frame
end QIso.Parabolic

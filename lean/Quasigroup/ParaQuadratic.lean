import Quasigroup.ParaLinear

/-! The polar form alone cannot force the vanishing diagonal in even
orthogonal characteristic. Keep the quadratic condition explicit. -/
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

def singular (v : V I K) := v.1 ⬝ᵥ v.2

omit [DecidableEq I] in
theorem skew_norm (sk : s.Skew) (v : V I K) : s.form v v = 2 * singular v := by
  have f (y : I → K) : s.σ ∘ y = y := funext (fun i => sk.identity _)
  rw [Shape.form,Shape.half,Shape.half,f,f,sk.eta,neg_one_mul,sub_neg_eq_add,
    dotProduct_comm v.2,two_mul]
  rfl

theorem bottom (s : Shape K) (X : Matrix I I K) (i j : I) :
    s.form (up X (0, Pi.single j 1)) (up X (0, Pi.single i 1)) =
      X i j - s.star (X j i) := by
  simp only [up_apply,zero_add,mulVec_single_one,Shape.form,half_axis,map_one,mul_one]
  rw [Shape.half,single_dotProduct,Function.comp_apply,one_mul]
  rfl

namespace Frame
variable (B : Frame (I := I) s G)

def Quadratic (s : Shape K) (G : Type w) [Group G] [DistribMulAction G (V I K)] :=
  s.Skew → ∀ (g : G) (x : V I K), singular x = 0 → singular (g • x) = 0

include B in
theorem odd (ne : (2 : K) ≠ 0) : Quadratic (I := I) s G := by
  intro sk g x t
  have e := B.isometry g x x
  rw [skew_norm sk,skew_norm sk,t,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left ne

variable (q : Quadratic (I := I) s G) {g : G} {X : Matrix I I K}
    (u : ∀ v : V I K, g • v = up X v)

include B u in
theorem paired (i j : I) : s.star (X j i) = X i j := by
  have e := B.isometry g (0,Pi.single j 1) (0,Pi.single i 1)
  rw [u,u,bottom] at e
  have z : s.form (0,Pi.single j 1) (0,Pi.single i 1) = 0 := by
    rw [Shape.form,Shape.half_zero,Shape.half,single_dotProduct,Function.comp_apply]
    simp
  exact (sub_eq_zero.mp (e.trans z)).symm

include B q u in
theorem legal : s.Good X := by
  refine s.complete X (B.paired u) ?_
  intro sk i
  have e := q sk g (0,Pi.single i 1) (zero_dotProduct _)
  rw [u,up_apply,singular] at e
  simpa only [zero_add,mulVec_single_one,dotProduct_single,mul_one] using e

end Frame

end QIso.Parabolic

import Quasigroup.ParaQuadratic

/-! An element fixing the first half pointwise is a unique upper
transformation. Preservation of the quadratic cone is used only on the skew shape. -/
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

namespace Frame
variable (B : Frame (I := I) s G)

variable (q : Quadratic (I := I) s G)

include B
variable {g : G} (fixed : ∀ x : I → K, g • (x,(0 : I → K)) = (x,0))
include fixed

theorem fixes_quotient (v : V I K) : (g • v).2 = v.2 := by
  apply ext_half (s := s)
  intro x
  have e := B.isometry g (x,0) v
  rw [fixed] at e
  simpa only [Shape.form,Shape.half_zero,mul_zero,sub_zero] using e

theorem acts_above (v : V I K) : g • v = up (B.crossMatrix g) v := by
  apply Prod.ext
  · change _ = v.1 + B.crossMatrix g *ᵥ v.2
    rw [B.crossMatrix_apply]
    have e : (v.1,0) + ((0 : I → K),v.2) = v := by simp
    conv_lhs => rw [←e,smul_add,fixed]
    rfl
  exact B.fixes_quotient fixed v

include q in
theorem pointwise : ∃ X, s.Good X ∧ B.radical X = g := by
  have m := B.legal q (B.acts_above fixed)
  refine ⟨_,m,B.faithful fun v => ?_⟩
  rw [B.effect m,B.acts_above fixed]

end Frame
end QIso.Parabolic

import Quasigroup.ParaLocal

/-! The correction on the radical does not change any value on the
linear part. The involution is retained in the half-pairing. -/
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

open Gluing Gluing.Patch
attribute [local instance] BlockTest.adjoint
attribute [local instance 2000] BlockTest.adjointSmul

omit [DecidableEq I] in
theorem scalar (s : Shape K) (x y : I → K) (c : K) :
    s.half x (c • y) = s.σ c • s.half x y := by
  have e : s.σ ∘ (c • y) = s.σ c • (s.σ ∘ y) := by
    ext
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul]
  rw [Shape.half,e,dotProduct_smul]
  rfl

theorem commute (g : SpecialLinearGroup I K) (c : K) (v : V I K) :
    B.levi g • potential c v = potential c (B.levi g • v) := by
  apply Prod.ext
  · rw [B.first,potential_apply,potential_apply,mulVec_zero]
  apply ext_half (s := s)
  intro x
  rw [B.half,potential_apply,potential_apply,scalar,scalar,B.half]

theorem fixes_potential (g : SpecialLinearGroup I K) (c : K) :
    B.levi g • (potential c : A I K) = potential c := by
  apply AddMonoidHom.ext
  intro v
  rw [BlockTest.conjugate_apply,B.commute,smul_inv_smul]

def part : Subgroup G :=
  B.levi.range ⊔ Subgroup.closure {g | ∃ X, s.Good X ∧ B.radical X = g}

theorem local_all {W : Type r} [AddCommGroup W] [DistribMulAction G W]
    (P : Patch G W) (z : W) (l : ∀ g, P.error (B.levi g) = B.levi g • z - z)
    (r : ∀ X, s.Good X → P.error (B.radical X) = B.radical X • z - z) :
    P.PrincipalOn B.part z := by
  have e : B.part ≤ (P.changeOrigin z).homogeneous := by
    refine sup_le ?_ ((Subgroup.closure_le _).mpr ?_)
    · rintro _ ⟨g,rfl⟩
      exact (P.changed_zero _ _).mpr (l g)
    rintro _ ⟨X,m,rfl⟩
    exact (P.changed_zero _ _).mpr (r X m)
  exact fun g m => (P.changed_zero _ _).mp (e m)

end Frame
end QIso.Parabolic

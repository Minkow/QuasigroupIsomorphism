import Quasigroup.ParaDual

/-! A split frame requires membership of the linear and unipotent
matrices and preservation of the displayed pairing. The dual action follows. -/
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

structure Frame (s : Shape K) (G : Type w) [Group G] [DistribMulAction G (V I K)] where
  faithful : ∀ {a b : G}, (∀ v : V I K, a • v = b • v) → a = b
  isometry : ∀ (g : G) (v w : V I K), s.form (g • v) (g • w) = s.form v w
  levi : SpecialLinearGroup I K →* G
  first : ∀ g (v : V I K), (levi g • v).1 = g.val *ᵥ v.1
  left : ∀ g (x : I → K), (levi g • (x, (0 : I → K))).2 = 0
  upper : ∀ X : Matrix I I K, s.Good X → ∃ g : G, ∀ v : V I K, g • v = up X v

namespace Frame
variable (B : Frame (I := I) s G)

theorem position (g : SpecialLinearGroup I K) (x : I → K) :
    B.levi g • (x, (0 : I → K)) = (g.val *ᵥ x,0) :=
  Prod.ext (B.first _ _) (B.left _ _)

theorem half (g : SpecialLinearGroup I K) (x : I → K) (v : V I K) :
    s.half x (B.levi g • v).2 = s.half ((g⁻¹).val *ᵥ x) v.2 := by
  have e := B.isometry (B.levi g) (B.levi (g⁻¹) • (x, (0 : I → K))) v
  rw [←MulAction.mul_smul,←map_mul,mul_inv_cancel,map_one,one_smul,B.position] at e
  simpa only [Shape.form,Shape.half_zero,mul_zero,sub_zero] using e

theorem ext_half {y z : I → K} (e : ∀ x, s.half x y = s.half x z) : y = z := by
  apply sub_eq_zero.mp
  apply s.nondegenerate
  intro x
  apply add_right_cancel (b := s.half x z)
  rw [←s.add_half,sub_add_cancel,zero_add,e]

theorem second (g : SpecialLinearGroup I K) (v : V I K) :
    (B.levi g • v).2 = (B.levi g • ((0 : I → K),v.2)).2 := by
  apply ext_half (s := s)
  intro x
  rw [B.half,B.half]

def radical (X : Matrix I I K) : G :=
  if m : s.Good X then (B.upper X m).choose else 1

theorem effect {X : Matrix I I K} (m : s.Good X) (v : V I K) : B.radical X • v = up X v := by
  rw [radical,dif_pos m]
  exact (B.upper X m).choose_spec v

theorem sum {X Y : Matrix I I K} (a : s.Good X) (b : s.Good Y) :
    B.radical (X+Y) = B.radical X * B.radical Y := by
  apply B.faithful
  intro v
  rw [MulAction.mul_smul,B.effect (.add a b),B.effect b,B.effect a,up_apply,up_apply,up_apply,add_mulVec]
  exact Prod.ext (by dsimp only; abel) rfl

theorem inv {X : Matrix I I K} (a : s.Good X) : (B.radical X)⁻¹ = B.radical (-X) := by
  apply inv_eq_of_mul_eq_one_left
  rw [←B.sum a.neg a,neg_add_cancel]
  apply B.faithful
  intro v
  rw [B.effect .zero,one_smul,up_apply,zero_mulVec,add_zero]

end Frame

end QIso.Parabolic

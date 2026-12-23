import Quasigroup.SignedRootFlag

/-! The coefficient on the second arrow is forced by the norm-one
identity. This calculation keeps both half choices and the field twist. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

open Moving

theorem sign_link (s : Shape K) (d : Side) : -sign s (opp d) * s.η = s.σ (sign s d) := by
  cases d
  · change - -s.σ s.η * s.η = s.σ 1
    rw [neg_neg,mul_comm,s.norm,map_one]
  change -(1:K)*s.η = s.σ (-s.σ s.η)
  rw [map_neg,s.invol,neg_one_mul]

theorem sign_ne (s : Shape K) (d : Side) : sign s d ≠ 0 := by
  cases d
  · exact one_ne_zero
  exact neg_ne_zero.mpr ((map_ne_zero s.σ).mpr s.eta_ne)

theorem weight_coeff (s : Shape K) (d : Side) (x : K) :
    weight s d x = s.η * sign s d * s.σ x := by
  cases d
  · change _ = s.η * 1 * s.σ x
    rw [mul_one]
    rfl
  change -s.σ x = s.η * -s.σ s.η * s.σ x
  rw [mul_neg,s.norm,neg_one_mul]

theorem weight_first (s : Shape K) (d e : Side) (x : K) :
    weight s e (s.σ (x * sign s d)) = (x * sign s d) * weight s e 1 := by
  rw [weight_coeff,weight_coeff,s.invol,map_one,mul_one,mul_comm]

theorem weight_second (s : Shape K) (d e : Side) (x : K) :
    s.σ (x * sign s d) * sign s e = -sign s (opp d) * weight s e x := by
  rw [weight_coeff,map_mul,←sign_link]
  ac_rfl

theorem reach (s : Shape K) (d : Side) (y : K) :
    ∃ x, s.σ (x * sign s d) = y :=
  ⟨s.σ y / sign s d,by rw [div_mul_cancel₀ _ (sign_ne _ _),s.invol]⟩

end QIso.Signed

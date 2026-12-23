import Quasigroup.ParaOrdinary

/-! A fixed diagonal has a trace preimage unless every trace is zero.
The exceptional case is exactly the skew shape. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

namespace Shape
variable (s : Shape K)

def Skew := ∀ z : K, z + s.star z = 0

theorem Skew.negative {s : Shape K} (h : s.Skew) (z : K) : s.star z = -z :=
  eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h z)

theorem Skew.eta {s : Shape K} (h : s.Skew) : s.η = -1 := by
  simpa [star] using h.negative 1

theorem Skew.identity {s : Shape K} (h : s.Skew) (z : K) : s.σ z = z := by
  have t := h.negative z
  change s.η * s.σ z = -z at t
  simpa only [h.eta,neg_one_mul,neg_inj] using t

theorem traced {z : K} (fixed : s.star z = z) (skew : s.Skew → z = 0) :
    ∃ a, a + s.star a = z := by
  by_cases eq : s.Skew
  · exact ⟨0,by rw [skew eq,map_zero,add_zero]⟩
  unfold Skew at eq
  push Not at eq
  obtain ⟨a,e⟩ := eq
  let t := a+s.star a
  have stable : s.star t = t := by unfold t; rw [map_add,s.star_star,add_comm]
  have f : s.σ (z / t) = z / t := by
    apply mul_left_cancel₀ (show t ≠ 0 from e)
    calc
      t * s.σ (z/t) = s.star (z/t*t) := by rw [s.star_mul,stable]
      _ = z := by rw [div_mul_cancel₀ _ e,fixed]
      _ = t * (z/t) := (mul_div_cancel₀ _ e).symm
  refine ⟨z/t * a,?_⟩
  rw [s.star_mul,f,mul_comm (s.star a),←mul_add]
  exact div_mul_cancel₀ _ e

end Shape
end QIso.Parabolic

import Quasigroup.WittPick
import Mathlib.Algebra.Field.ZMod

/-! Convert one prime-field coordinate to the full field value by testing its scalar multiples. The normalization at one separates distinct candidates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]


variable {p : ℕ} [Fact p.Prime] (τ : K →+ ZMod p) (one : τ 1 = 1)

include one in
theorem separates {x y : K} (h : ∀ a : K, τ (a*x) = τ (a*y)) : x = y := by
  by_contra n
  have e := sub_eq_zero.mpr (h (x-y)⁻¹)
  rw [←map_sub,←mul_sub,inv_mul_cancel₀ (sub_ne_zero.mpr n),one] at e
  exact one_ne_zero e

variable [Finite K]

def recoverValue (g : K → ZMod p) :=
  pick (elements K) (fun z => decide (∀ a, τ (a*z) = g a)) 0

theorem lookup {g : K → ZMod p} {y : K} (one : τ 1 = 1)
    (h : ∀ a : K, τ (a*y) = g a) : recoverValue τ g = y := by
  have w := locate (fun z => decide (∀ a, τ (a*z) = g a)) 0 ⟨y,decide_eq_true h⟩
  exact separates τ one (fun a => (of_decide_eq_true w a).trans (h a).symm)

def reconstruct (F : X → X → ZMod p) (x y : X) :=
  recoverValue τ (fun a => F x (a • y))

theorem reconstructs (O : Model K X) {F : X → X → ZMod p} (one : τ 1 = 1)
    (e : ∀ x y, F x y = τ (O.B x y)) : reconstruct τ F = O.B.val := by
  funext x y
  exact lookup τ one (fun a => by rw [e,O.B.scale])

end QIso.Polar


import Quasigroup.TrimSplit
import Quasigroup.TrimLinear
import Quasigroup.TrimScale

/-! A restriction with explicit coordinates. Count the two halves separately for the dimension budget, and once for the plane count. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Module Subgroup Matrix Cut Parabolic Hyperbolic
universe u v w z
variable {K : Type u} [Field K] {X : Type u} [AddCommGroup X] [Module K X]
set_option maxHeartbeats 620000

inductive Axes (K X : Type u) [Field K] [AddCommGroup X] [Module K X]
  | linear (e : X ≃ₗ[K] (Fin (slots (finrank K X)) → K) × (Fin (finrank K X % 4) → K))
  | split (O : Polar.Model K X) (s : Standard O.s) (C : Polar.Chart O (pairs (finrank K X)))

namespace Axes

def group : Axes K X → Type u
  | .linear _ => SpecialLinearGroup (Fin (slots (finrank K X))) K
  | .split O _ _ => ↥(elementaryGroup O.s (Fin (pairs (finrank K X))))

instance instanceGroup (A : Axes K X) : Group A.group := by
  cases A <;> simp only [group] <;> infer_instance

def incl (A : Axes K X) : A.group →* (X ≃ₗ[K] X) :=
  match A with
  | .linear e => diag e
  | .split O _ C => (embed C).comp (elementaryGroup O.s _).subtype

def rank : Axes K X → ℕ
  | .linear _ => slots (finrank K X)
  | .split _ _ _ => pairs (finrank K X)

def width : Axes K X → ℕ
  | .linear _ => slots (finrank K X)
  | .split _ _ _ => 2 * pairs (finrank K X)

variable (A : Axes K X)

theorem injective : Function.Injective A.incl := by
  cases A with
  | linear e => exact diag_inj e
  | split O _ C => exact fun _ _ h => Subtype.ext (faithful C h)

instance [Finite X] : Finite A.group :=
  @Finite.of_injective _ _ (finite_aut (K := K) (X := X)) _ A.injective

theorem sizes : 4 ∣ A.rank ∧ A.rank ≤ A.width ∧ A.width ≤ finrank K X ∧
    finrank K X ≤ A.width + 10 ∧ finrank K X ≤ 2*A.rank + 10 := by
  obtain ⟨a,b,c⟩ := slots_size (finrank K X)
  obtain ⟨d,f,g⟩ := shape (finrank K X)
  cases A <;> simp only [rank,width] <;> omega

end Axes

end QIso.Trim


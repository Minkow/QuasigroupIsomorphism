import Quasigroup.HyperbolicGroup

/-! The two pure subspaces. Mixed pairings use the conjugate of the lower coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic Matrix
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}

def high (x : I → K) : V I K := (x,0)
def low (x : I → K) : V I K := (0,x)
def bar (s : Shape K) (x : I → K) := s.σ ∘ x

omit [Fintype I] in
theorem twice (s : Shape K) (x : I → K) : bar s (bar s x) = x := funext fun _ => s.invol _

theorem high_left (s : Shape K) (x : I → K) (z : V I K) :
    s.form (high x) z = x ⬝ᵥ bar s z.2 := by
  rw [Shape.form,high,Shape.half_zero,mul_zero,sub_zero]
  rfl

theorem low_right (s : Shape K) (x : I → K) (z : V I K) :
    s.form z (low x) = z.1 ⬝ᵥ bar s x := by
  have e : s.σ ∘ (0 : I → K) = 0 := funext fun _ => map_zero _
  simp only [Shape.form,low,Shape.half,e,dotProduct_zero,mul_zero,sub_zero]
  rfl

theorem high_high (s : Shape K) (x y : I → K) : s.form (high x) (high y) = 0 := by
  have e : bar s (0 : I → K) = 0 := funext fun _ => map_zero _
  rw [high_left]
  change x ⬝ᵥ bar s 0 = 0
  rw [e,dotProduct_zero]

theorem low_low (s : Shape K) (x y : I → K) : s.form (low x) (low y) = 0 := by
  rw [low_right]
  exact zero_dotProduct _

theorem null_high (s : Shape K) (x : I → K) : Null s (high x) :=
  ⟨high_high s x x,fun _ => dotProduct_zero x⟩

theorem null_low (s : Shape K) (x : I → K) : Null s (low x) :=
  ⟨low_low s x x,fun _ => zero_dotProduct x⟩

omit [Fintype I] in
theorem high_smul (t : K) (x : I → K) : high (t • x) = t • high x := by simp [high]

omit [Fintype I] in
theorem low_smul (t : K) (x : I → K) : low (t • x) = t • low x := by simp [low]

omit [Fintype I] in
theorem parts (v : V I K) : high v.1 + low v.2 = v := by simp [high,low]

end QIso.Hyperbolic


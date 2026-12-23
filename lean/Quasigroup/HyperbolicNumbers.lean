import Quasigroup.HyperbolicTwo

/-! Uniform arithmetic for the auxiliary coordinate block. All inequalities hold for growing index exponent and field size. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

def reserve (b : ℝ) := ⌊1344*b⌋₊+1

theorem numbers {n : ℕ} {b : ℝ} (p : 0 ≤ b) (r : 27000*(1+b) ≤ n) :
    200*(1+b) ≤ n ∧ reserve b ≤ n ∧
    ∀ i j : ℕ, (i:ℝ) ≤ 336*b → (j:ℝ) ≤ 336*b →
      2*(i+j) < reserve b ∧
      2*(4*(i+j+2*reserve b)+28) < n ∧ (4*(i+j+2*reserve b):ℕ) ≤ 13440*b+8 := by
  have a : (reserve b:ℝ) ≤ 1344*b+1 := by
    simp only [reserve,Nat.cast_add,Nat.cast_one]
    exact add_le_add_right (Nat.floor_le (show 0 ≤ 1344*b by positivity)) _
  have e : 1344*b < (reserve b:ℝ) := by
    simp only [reserve,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  refine ⟨by linarith,Nat.cast_le (α := ℝ) |>.mp (by linarith),?_⟩
  intro i j t u
  constructor
  · apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith
  constructor
  · apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith
  push_cast
  linarith

end QIso.Hyperbolic


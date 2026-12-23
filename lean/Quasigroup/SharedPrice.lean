import Quasigroup.SharedProjection

/-! Charge one pair of short bases per ordered coordinate pair. The exponent for all transported formulas at a fixed target is at most 136 times T to the ninth. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}
open Plot Palette Numbering.Paper
open scoped Forecast Panel
variable {p d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}

def cost (T : ℕ) := 136*T^9

theorem allowed (v : 2 ≤ T) (l : r ≤ T) : allowance T r ≤ 34*T^6 := by
  unfold allowance per
  rw [show 34*T^6 = 17*T^5*(2*T) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

theorem sizes (v : 2 ≤ T) (l : r ≤ T) :
    allowance T r ≤ matrixBits T ∧ cost T ≤ matrixBits T ∧
    cost T ≤ prefixBits T / 2 := by
  have t : 0 < T := by omega
  have a := Nat.pow_le_pow_right t (by decide : 6 ≤ 10)
  have b := Nat.pow_le_pow_right t (by decide : 9 ≤ 10)
  have c := Nat.pow_le_pow_right t (by decide : 10 ≤ 20)
  have m := allowed v l
  unfold matrixBits prefixBits cost
  rw [mul_pow,mul_pow]
  omega

theorem charge (v : 2 ≤ T) (l : r ≤ T) (b : n ≤ 2*T) :
    (allowance T r*n+allowance T r*n)*r*r ≤ cost T := by
  have w := Nat.mul_le_mul (allowed v l) b
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add w w) l) l).trans_eq ?_
  unfold cost
  ring

end QIso.Shared


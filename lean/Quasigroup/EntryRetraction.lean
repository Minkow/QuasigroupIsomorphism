import Quasigroup.UnitMotion

/-! Equivariant retraction onto the admissible entries and the
cyclic trace identity for the scalar average. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Coefficient
open Matrix
universe u v w
variable {K : Type u} [Field K] {E : Type v} [Ring E]
    {N : Type w} [Fintype N] [DecidableEq N]
    {U : AddSubgroup (Matrix N N E)} {ρ : K →+* E} {i j k l m : N} {x : E}

variable {p : ℕ} [Fact p.Prime]

structure BimoduleMap (ρ : K →+* E) (U : AddSubgroup E) extends Retract U where
  left : ∀ a x, f (ρ a*x) = ρ a * f x
  right : ∀ a x, f (x*ρ a) = f x * ρ a

variable [Fintype K] [CharP K p] [Module (ZMod p) E]

def Closed.retract (h : Closed ρ U) (big : 5 ≤ Fintype.card N) (p : ℕ)
    [Fact p.Prime] [CharP K p] [Module (ZMod p) E] : BimoduleMap ρ (entries U) where
  toRetract := (both ρ).retract (entries U)
    (fun g _ t => h.right_mem big (h.left_mem big t g.1) _) (good_pair p K)
  left a y := by
    change (both ρ).averaged p (entries U) (ρ a*y) = ρ a * (both ρ).averaged p (entries U) y
    by_cases e : a = 0
    · rw [e,map_zero,zero_mul,map_zero,zero_mul]
    have t := (both ρ).equivariant (p := p) (U := entries U) (Units.mk0 a e,1) y
    rw [both_left,both_left] at t
    exact t
  right a y := by
    change (both ρ).averaged p (entries U) (y*ρ a) = (both ρ).averaged p (entries U) y * ρ a
    by_cases e : a = 0
    · rw [e,map_zero,mul_zero,map_zero,mul_zero]
    have t := (both ρ).equivariant (p := p) (U := entries U) (1,(Units.mk0 a e)⁻¹) y
    rw [both_right,both_right] at t
    exact t

variable (p ρ)
abbrev average := (conjugate ρ).central p

omit [CharP K p] in
theorem cyclic (a : K) (y : E) : average ρ p (ρ a * y) = average ρ p (y * ρ a) := by
  by_cases e : a = 0
  · rw [e,map_zero,zero_mul,mul_zero]
  let g := Units.mk0 a e
  have m : (conjugate ρ).move g (y * ρ a) = ρ a * y := by
    change ρ g * (y * ρ g) * ρ (↑g⁻¹) = _
    rw [mul_assoc,mul_assoc,←map_mul,Units.mul_inv,map_one,mul_one]
    rfl
  exact (congrArg (average ρ p) m.symm).trans
    ((conjugate ρ).central_const g _)

omit [CharP K p] in
theorem commutes (a : K) (y : E) : ρ a * average ρ p y = average ρ p y * ρ a := by
  by_cases e : a = 0
  · rw [e,map_zero,zero_mul,mul_zero]
  let g := Units.mk0 a e
  have t := (conjugate ρ).central_fixed (p := p) g y
  rw [conjugate_eq] at t
  have q := congrArg (· * ρ g) t
  dsimp only at q
  rw [mul_assoc _ (ρ (↑g⁻¹)),←map_mul,Units.inv_mul,map_one,mul_one] at q
  exact q

theorem central_value {y : E} (h : ∀ a, ρ a * y = y * ρ a) : average ρ p y = y := by
  apply (conjugate ρ).central_same (good_units p K)
  intro g
  rw [conjugate_eq,h,mul_assoc,←map_mul,Units.mul_inv,map_one,mul_one]

end QIso.Coefficient

import Quasigroup.CornerSupport
import Mathlib.Tactic.Group

/-! Evaluate a commutator on one endpoint, using a spare index.
No isomorphism between the moving summands is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} {R : Type u} [Ring R] {C : Type w} [Group C]
    {i j k : I} {x y a b p q r : R} {m n : ℕ}


theorem Supported.diagonal (h : Supported (p+q) x)
    (perp : q*p = 0) (f : q*y = q) (g : y*q = q) (unit : y*a = 1)
    (comm : Commute x y) (corner : p*(x*y)*p = p*y*p) :
    p*(x-1)*p = 0 := by
  let w := 1-(p+q)
  have hw : (x-1)*w = 0 := by rw [sub_mul,one_mul]; exact sub_eq_zero.mpr h.2
  have z : p*(x-1)*y*p = 0 := by
    rw [mul_assoc p (x-1),sub_mul,one_mul,mul_sub,sub_mul,corner,sub_self]
  have t : p*(x-1)*y*w = 0 := by
    rw [mul_assoc p (x-1),((comm.sub_left (Commute.one_left y)).eq),mul_assoc,
      mul_assoc,hw,mul_zero,mul_zero]
  have u : p*(x-1)*y*(1-q) = 0 := by
    rw [show 1-q = p+w by dsimp [w]; abel,mul_add,z,t,add_zero]
  have m : Commute y (1-q) :=
    (Commute.one_right y).sub_right (g.trans f.symm)
  have v : p*(x-1)*(1-q) = 0 := by
    rw [mul_assoc _ y,m.eq,←mul_assoc] at u
    simpa only [mul_assoc,unit,mul_one,zero_mul] using congrArg (fun b => b*a) u
  rw [show p*(x-1)*p = p*(x-1)*(1-q)*p by rw [mul_assoc _ (1-q),sub_mul,
    one_mul,perp,sub_zero],v,zero_mul]

theorem clamp {s t g : C} (e : ⁅s,t⁆ = g) (ρ : C →* R)
    (l : p*ρ s = p) (r : ρ s*p = p) :
    p*(ρ g*ρ t)*p = p*ρ t*p := by
  have f : ρ s⁻¹*p = p := by
    have a := congrArg (fun b => ρ s⁻¹*b) r
    simpa only [←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul] using a.symm
  rw [←e,←map_mul,commutatorElement_def,inv_mul_cancel_right,
    map_mul,map_mul,←mul_assoc,←mul_assoc,l,mul_assoc,f]

theorem clamp_flip {s t g : C} (e : ⁅s,t⁆ = g) (c : Commute g t) : ⁅t⁻¹,s⁆ = g := by
  calc
    ⁅t⁻¹,s⁆ = t⁻¹*g*t := by rw [←e,commutatorElement_def,commutatorElement_def]; group
    _ = g := by rw [mul_assoc,c.eq,inv_mul_cancel_left]

end QIso.Corners

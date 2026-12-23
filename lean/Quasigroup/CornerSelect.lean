import Quasigroup.CornerMask
import Mathlib.Algebra.Group.Commute.Basic

/-! Idempotence and orthogonality require no extension of scalars.
All formulas are evaluated in the endomorphism ring itself. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} {R : Type u} [Ring R] {C : Type w} [Group C]
    {i j k : I} {x y a b p q r : R} {m n : ℕ}

variable {z : ℤ} {ρ : C →* R} {s t g : C}

theorem involution_mask (ρ : C →* R) (h : s*s = 1) (u : (z:R)*4 = 1) :
    Supported (mask ρ z s) (ρ s) := by
  have sq : ρ s*ρ s = 1 := by rw [←map_mul,h,map_one]
  have e : s⁻¹ = s := inv_eq_of_mul_eq_one_right h
  apply mask_support
  rw [mask,e,mul_assoc,lap,sub_mul,add_mul,add_mul,mul_sub (ρ s),sq,mul_one]
  rw [show (1 : R)*(ρ s-1)+1*(ρ s-1)-((1-ρ s)+(1-ρ s)) = 4*(ρ s-1) by noncomm_ring,
    ←mul_assoc,u,one_mul]

theorem cubic_mask (ρ : C →* R) (h : s*s*s = 1) (u : (z:R)*3 = 1) :
    Supported (mask ρ z s) (ρ s) := by
  have sq : ρ s*ρ s = ρ s⁻¹ := by rw [←map_mul,inv_eq_of_mul_eq_one_left h]
  have back : ρ s⁻¹*ρ s = 1 := by rw [←map_mul,inv_mul_cancel,map_one]
  apply mask_support
  rw [mask,mul_assoc,lap,sub_mul,add_mul,add_mul,mul_sub (ρ s),mul_sub (ρ s⁻¹),
    sq,back,mul_one,mul_one]
  rw [show (1 : R)*(ρ s-1)+1*(ρ s-1)-(ρ s⁻¹-ρ s+(1-ρ s⁻¹)) = 3*(ρ s-1) by
        noncomm_ring,←mul_assoc,u,one_mul]

def MixedZero (ρ : C →* R) (s t : C) := (ρ s-1)*(ρ t-1) = 0

namespace MixedZero
variable (h : MixedZero ρ s t)
include h

theorem expand : ρ s*ρ t = ρ s+ρ t-1 := by
  unfold MixedZero at h
  rw [sub_mul,one_mul,mul_sub,mul_one,sub_eq_zero] at h
  rw [sub_eq_iff_eq_add.mp h]
  abel

theorem flip : MixedZero ρ s⁻¹ t := by
  have e := congrArg (fun b => ρ s⁻¹*b) h
  unfold MixedZero
  dsimp only at e
  rw [←mul_assoc,mul_sub (ρ s⁻¹),←map_mul,inv_mul_cancel,map_one,mul_one,mul_zero] at e
  rw [←neg_sub 1 (ρ s⁻¹),neg_mul,e,neg_zero]

theorem rev : MixedZero ρ s t⁻¹ := by
  have e := congrArg (fun b => b*ρ t⁻¹) h
  unfold MixedZero
  dsimp only at e
  rw [mul_assoc,sub_mul _ _ (ρ t⁻¹),←map_mul,mul_inv_cancel,map_one,one_mul,zero_mul] at e
  rw [←neg_sub 1 (ρ t⁻¹),mul_neg,e,neg_zero]

theorem cancel (z : ℤ) : mask ρ z s*mask ρ z t = 0 := by
  have a : ρ s*(ρ t-1) = ρ t-1 := by
    have k := h
    rwa [MixedZero,sub_mul,one_mul,sub_eq_zero] at k
  have b := mask_zero a z
  rw [mul_sub,mul_one,sub_eq_zero] at b
  exact mask_left b z

theorem combine (e : Commute s t) (z : ℤ) :
    mask ρ z (s*t) = mask ρ z s + mask ρ z t := by
  rw [mask,mask,mask,mul_inv_rev,←e.inv_inv.eq,map_mul,map_mul,
    h.expand,h.flip.rev.expand,←mul_add]
  unfold lap
  congr 1
  abel

end MixedZero

end QIso.Corners

import Quasigroup.CornerSupport

/-! The same integral Laplacian isolates the moving summand of
an involution or an order-three test on a primary group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} {R : Type u} [Ring R] {C : Type w} [Group C]
    {i j k : I} {x y a b p q r : R} {m n : ℕ}

variable {z : ℤ} {ρ : C →* R} {s t g : C}

def mask (ρ : C →* R) (z : ℤ) (s : C) := (z:R)*lap (ρ s) (ρ s⁻¹)

theorem mask_inv (ρ : C →* R) (z : ℤ) (s : C) : mask ρ z s⁻¹ = mask ρ z s := by
  rw [mask,mask,inv_inv,lap,lap,add_comm (ρ s⁻¹)]

theorem mask_swap (e : s*g = g*t) (ρ : C →* R) (z : ℤ) :
    mask ρ z s * ρ g = ρ g * mask ρ z t := by
  have f : s⁻¹*g = g*t⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq,mul_assoc,←e,inv_mul_cancel_left]
  rw [mask,mask,mul_assoc,←mul_assoc (ρ g),←Int.cast_comm,mul_assoc (z:R) (ρ g)]
  simp only [lap,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,←map_mul,e,f]

theorem mask_zero (e : ρ s*a = a) (z : ℤ) : mask ρ z s*a = 0 := by
  have f : ρ s⁻¹*a = a := by
    have k := congrArg (fun r => ρ s⁻¹*r) e
    simpa only [←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul] using k.symm
  rw [mask,mul_assoc,lap,sub_mul,add_mul,add_mul,one_mul,e,f,sub_self,mul_zero]

theorem mask_left (e : a*ρ s = a) (z : ℤ) : a*mask ρ z s = 0 := by
  have f : a*ρ s⁻¹ = a := by
    have k := congrArg (fun r => r*ρ s⁻¹) e
    simpa only [mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one] using k.symm
  rw [mask,←mul_assoc,←Int.cast_comm,mul_assoc,lap,mul_sub,mul_add,mul_add,mul_one,e,f,
    sub_self,mul_zero]

theorem mask_support (e : mask ρ z s*(ρ s-1) = ρ s-1) :
    Supported (mask ρ z s) (ρ s) := by
  have h := mask_swap (s := s) (t := s) (g := s) rfl ρ z
  have a : (1-mask ρ z s)*ρ s = 1-mask ρ z s := by
    apply sub_eq_zero.mp
    rw [show (1-mask ρ z s)*ρ s - (1-mask ρ z s) = (1-mask ρ z s)*(ρ s-1) by
          rw [mul_sub,mul_one],sub_mul,one_mul,e,sub_self]
  exact ⟨a,by simpa only [mul_sub,mul_one,sub_mul,one_mul,h] using a⟩

theorem mask_idem (h : Supported (mask ρ z s) (ρ s)) :
    mask ρ z s * mask ρ z s = mask ρ z s := by
  have e := mask_zero h.2 z
  rwa [mul_sub,mul_one,sub_eq_zero,eq_comm] at e

end QIso.Corners

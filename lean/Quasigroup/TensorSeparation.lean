import Quasigroup.SeparatePowers
import Quasigroup.TensorAction

/-! If the same orientation is used in both slots then there are
no fixed tensors. This statement is over the ground field and
does not require an eigenbasis. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace QIso.BlockTest
open Module
universe u v w
variable {K : Type u} [CommRing K] {X : Type v} {Y : Type w}
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {A : End K X} {B C : End K Y} {z : X ⊗[K] Y}

def first (z : X ⊗[K] Y) : End K X →+ (X ⊗[K] Y) :=
  AddMonoidHom.mk' (fun T => TensorProduct.map T (1 : End K Y) z) fun _ _ => by
    dsimp only
    rw [TensorProduct.map_add_left,LinearMap.add_apply]

def second (z : X ⊗[K] Y) : End K Y →+ (X ⊗[K] Y) :=
  AddMonoidHom.mk' (fun T => TensorProduct.map (1 : End K X) T z) fun _ _ => by
    dsimp only
    rw [TensorProduct.map_add_right,LinearMap.add_apply]

theorem first_one (z : X ⊗[K] Y) : first z 1 = z := by
  change TensorProduct.map (1 : End K X) (1 : End K Y) z = z
  rw [TensorProduct.map_one,End.one_apply]

theorem first_zero (z : X ⊗[K] Y) (U T) (h : first z T = 0) : first z (U*T) = 0 := by
  change TensorProduct.map (U*T) (1 : End K Y) z = 0
  rw [← one_mul (1 : End K Y),TensorProduct.map_mul,End.mul_apply]
  change TensorProduct.map U (1 : End K Y) (first z T) = _
  rw [h,map_zero]

theorem shift (inv : C*B = 1) (h : TensorProduct.map A B z = z) (n : ℕ) :
    first z (A^n) = second z (C^n) := by
  have e : C^n * B^n = 1 := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul]
    | succ n ih => rw [pow_succ,pow_succ' B,mul_assoc,← mul_assoc C,inv,one_mul,ih]
  have k : TensorProduct.map (A^n) (B^n) z = z := by
    clear e
    rw [← TensorProduct.map_pow]
    induction n with
    | zero => rw [pow_zero,End.one_apply]
    | succ n ih => rw [pow_succ,End.mul_apply,h,ih]
  change TensorProduct.map (A^n) (1 : End K Y) z = TensorProduct.map (1 : End K X) (C^n) z
  conv_rhs => rw [← k,← End.mul_apply,← TensorProduct.map_mul,one_mul,e]

namespace Shape
variable (a : Shape)

theorem same_tensor (ha : a.forward A = 0) (hb : a.forward B = 0)
    (inv : C*B = 1) (h : TensorProduct.map A B z = z) : z = 0 := by
  have hc : a.backward C = 0 := by rw [a.reciprocal _ inv,hb,mul_zero]
  exact (first_one z).symm.trans (a.exclude _ _ (shift inv h) ha hc (first_zero _))

theorem same_dual (ha : a.backward A = 0) (hc : a.forward C = 0)
    (inv : C*B = 1) (h : TensorProduct.map A B z = z) : z = 0 :=
  (first_one z).symm.trans (a.reverse_exclude _ _ (shift inv h) ha hc (first_zero _))

end Shape
end QIso.BlockTest

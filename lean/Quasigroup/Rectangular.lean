import Quasigroup.Congruence
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Prod

/-! The commutator identity for opposite orientations. The cocycle need
only be defined and satisfy the law on the specified subgroup. -/
namespace QIso.Tensor
variable {R : Type*} [Ring R]

def shear (x : R) (hx : x*x = 0) : Rˣ where
  val := 1+x
  inv := 1-x
  val_inv := by rw [mul_sub,mul_one,add_mul,one_mul,hx,add_zero,add_sub_cancel_right]
  inv_val := by rw [sub_mul,one_mul,mul_add,mul_one,hx,add_zero,add_sub_cancel_right]

theorem rect_product {x y : R} (h : y*x = 0) : (x*y)*(x*y) = 0 := by
  rw [← mul_assoc, mul_assoc x, h, mul_zero,zero_mul]

theorem shear_relation {x y : R} (hx : x*x = 0) (hy : y*y = 0) (h : y*x = 0) :
    shear x hx * shear y hy = shear y hy * (shear (x*y) (rect_product h) * shear x hx) := by
  apply Units.ext
  change (1+x)*(1+y) = (1+y)*((1+x*y)*(1+x))
  have h' : x*y*x = 0 := by rw [mul_assoc,h,mul_zero]
  have h'' : y*(x*y) = 0 := by rw [← mul_assoc,h,zero_mul]
  rw [add_mul 1 (x*y),one_mul,mul_add (x*y),mul_one,h',add_zero,add_mul 1 y,
    one_mul, mul_add y, h'', mul_add y, mul_one,h,add_zero,add_zero]
  noncomm_ring

def twist (u : Rˣ) (d : R) := (u:R)*d*((u⁻¹:Rˣ):R)

theorem twist_left {x : R} (hx : x*x = 0) {a : R} (ha : a*x = 0) :
    twist (shear x hx) a = a + x*a := by
  change (1+x)*a*(1-x) = _
  rw [mul_assoc,mul_sub,mul_one,ha,sub_zero,add_mul,one_mul]

theorem twist_right {x : R} (hx : x*x = 0) {a : R} (ha : x*a = 0) :
    twist (shear x hx) a = a - a*x := by
  change (1+x)*a*(1-x) = _
  rw [add_mul,one_mul,ha,add_zero,mul_sub,mul_one]

theorem leibniz (S : Subgroup Rˣ) (D : Rˣ → R)
    (hd : ∀ a ∈ S, ∀ b ∈ S, D (a*b) = D a + twist a (D b))
    {x y : R} (hx : x*x = 0) (hy : y*y = 0) (h : y*x = 0)
    (ha : shear x hx ∈ S) (hb : shear y hy ∈ S)
    (hc : shear (x*y) (rect_product h) ∈ S)
    (h₁ : D (shear y hy)*x = 0) (h₂ : y*D (shear x hx) = 0)
    (h₃ : D (shear x hx)*x = 0) (h₄ : y*D (shear (x*y) (rect_product h)) = 0)
    (h₅ : D (shear (x*y) (rect_product h))*y = 0) :
    D (shear (x*y) (rect_product h)) = x*D (shear y hy) + D (shear x hx)*y := by
  have hh := congrArg D (shear_relation hx hy h)
  have h' : (x*y)*D (shear x hx) = 0 := by rw [mul_assoc,h₂,mul_zero]
  have h'' : D (shear x hx)*(x*y) = 0 := by rw [← mul_assoc,h₃,zero_mul]
  rw [hd _ ha _ hb,hd _ hb _ (S.mul_mem hc ha),hd _ hc _ ha,twist_left hx h₁,
    twist_right (rect_product h) h',h'',sub_zero,twist_right hy (by rw [mul_add,h₄,h₂,add_zero]),
    add_mul,h₅,zero_add] at hh
  exact sub_eq_zero.mp (by
    calc
      _ = -(D (shear x hx) + (D (shear y hy) + x*D (shear y hy))) +
        (D (shear y hy) + (D (shear (x*y) (rect_product h)) + D (shear x hx) -
          D (shear x hx)*y)) := by abel
      _ = 0 := by rw [hh,neg_add_cancel])

section Reference
variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Evaluate against a fixed rank-one test map. The D maps need only be
additive in their arguments and their outputs need not be K-linear. -/
def potential (e : W) (φ : W →ₗ[K] K) (D : (W →ₗ[K] V) →+ (W →+ V)) : V →+ V where
  toFun v := D (φ.smulRight v) e
  map_zero' := by
    rw [show φ.smulRight (0:V) = 0 by ext; simp, map_zero]; rfl
  map_add' v w := by
    rw [show φ.smulRight (v+w) = φ.smulRight v + φ.smulRight w by ext; simp [smul_add],map_add]
    rfl

theorem reference (e : W) (φ : W →ₗ[K] K) (he : φ e = 1)
    (Dik : (W →ₗ[K] V) →+ (W →+ V)) (Djk : (W →ₗ[K] U) →+ (W →+ U))
    (X : U →ₗ[K] V) (Dij : U →+ V)
    (h : ∀ Y : W →ₗ[K] U, ∀ w, Dik (X.comp Y) w = X (Djk Y w) + Dij (Y w)) (v : U) :
    Dij v = potential e φ Dik (X v) - X (potential e φ Djk v) := by
  have hz := h (φ.smulRight v) e
  have hxy : X.comp (φ.smulRight v) = φ.smulRight (X v) := by ext; simp
  rw [hxy, LinearMap.smulRight_apply, he, one_smul] at hz
  change Dij v = Dik _ e - X (Djk _ e)
  rw [hz,add_sub_cancel_left]

end Reference
end QIso.Tensor

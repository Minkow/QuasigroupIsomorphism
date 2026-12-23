import Quasigroup.TrimFix
import Quasigroup.SignedIndexKey

/-! Two records per omitted coordinate. For left cosets, record images on vectors and inverse images on functionals. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Module Subgroup Matrix Cut
universe u v w z
variable {K : Type u} [Field K] {X : Type u} [AddCommGroup X] [Module K X]
  {k b : ℕ} (e : X ≃ₗ[K] (Fin k → K) × (Fin b → K))
set_option maxHeartbeats 500000

variable [Finite K] [Finite X]

def images (g : X ≃ₗ[K] X) : (Fin b → K) →ₗ[K] X :=
  g.toLinearMap.comp (e.symm.toLinearMap.comp (LinearMap.inr K _ _))

def duals (g : X ≃ₗ[K] X) : X →ₗ[K] (Fin b → K) :=
  (LinearMap.snd K _ _).comp (e.toLinearMap.comp g.symm.toLinearMap)

theorem linear_cost (H : Subgroup (X ≃ₗ[K] X)) (le : H ≤ LinearEquiv.det.ker) :
    (diag e).range.relIndex H ≤ Nat.card X ^ (2*b) := by
  letI : FiniteDimensional K X := Module.Finite.of_finite
  let A := Pi.basisFun K (Fin b)
  let B := finBasis K X
  let code := fun a : H =>
    (fun i => images e a.val (A i),fun j => duals e a.val (B j))
  have cnt : Nat.card ((Fin b → X) × (Fin (finrank K X) → Fin b → K)) =
      Nat.card X ^ (2*b) := by
    rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,
      ← pow_mul,mul_comm b, pow_mul,← Module.natCard_eq_pow_finrank (V := X) (K := K),
      ← pow_add,two_mul]
  rw [←cnt]
  refine Signed.left_index _ _ code ?_
  intro a c eq
  have t : images e a.val = images e c.val :=
    A.ext (fun j => congrFun (congrArg Prod.fst eq) j)
  have u : duals e a.val = duals e c.val :=
    B.ext (fun j => congrFun (congrArg Prod.snd eq) j)
  apply fixed e (le (H.mul_mem (H.inv_mem a.property) c.property))
  · intro y
    change a.val.symm (c.val (e.symm (0,y))) = _
    have m : a.val (e.symm (0,y)) = c.val (e.symm (0,y)) := DFunLike.congr_fun t y
    rw [←m,LinearEquiv.symm_apply_apply]
  · intro x
    have m : (e (a.val.symm (c.val x))).2 = (e (c.val.symm (c.val x))).2 :=
      DFunLike.congr_fun u (c.val x)
    rw [LinearEquiv.symm_apply_apply] at m
    exact m

end QIso.Trim


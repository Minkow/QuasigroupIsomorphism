import Quasigroup.TrimTail

/-! The tail basis costs one image per vector. The remaining three images pay for signed elimination in the full polarization group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Subgroup Parabolic Hyperbolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I] {s : Shape K}

open Module Clifford.Embedded
variable {X : Type u} [AddCommGroup X] [Module K X]
  {n : ℕ} {O : Polar.Model K X} (C : Polar.Chart O n)
set_option maxHeartbeats 520000

variable [Finite K] [Finite X] (H : Subgroup (X ≃ₗ[K] X)) (h : H ≤ isometries O)
include h

theorem fixation :
    ((polar O.s (Fin n)).map (embed C)).relIndex H ≤ Nat.card X ^ finrank K C.W := by
  letI : FiniteDimensional K C.W := Module.Finite.of_finite
  let B := finBasis K C.W
  let code := fun g : H => fun i => g.val (tail C (B i))
  suffices e : ((polar O.s (Fin n)).map (embed C)).relIndex H ≤
      Nat.card (Fin (finrank K C.W) → X) by rwa [Nat.card_fun,Nat.card_fin] at e
  refine Signed.left_index _ _ code ?_
  intro a b eq
  have e : a.val.toLinearMap.comp (tail C) = b.val.toLinearMap.comp (tail C) :=
    B.ext (fun i => congrFun eq i)
  apply of_fixed C (h (H.mul_mem (H.inv_mem a.property) b.property))
  intro w
  change a.val.symm (b.val (tail C w)) = _
  rw [←show a.val (tail C w) = b.val (tail C w) from DFunLike.congr_fun e w,
    LinearEquiv.symm_apply_apply]

theorem price (many : 0 < n) :
    ((elementaryGroup O.s (Fin n)).map (embed C)).relIndex H ≤
      Nat.card X ^ (3 + finrank K C.W) := by
  haveI : Finite (X ≃ₗ[K] X) := finite_aut
  let E := (elementaryGroup O.s (Fin n)).map (embed C)
  let P := (polar O.s (Fin n)).map (embed C)
  have le : E ≤ P := map_mono (inside _ _)
  have w := relIndex_inf_mul_relIndex E P H
  rw [inf_of_le_left le] at w
  change E.relIndex H ≤ _
  rw [←w,pow_add]
  refine Nat.mul_le_mul ?_ (fixation C H h)
  apply (relIndex_le_of_le_right (show P ⊓ H ≤ P from inf_le_left) index_ne_zero_of_finite).trans
  unfold E P
  rw [relIndex_map_map_of_injective _ _ (faithful C)]
  refine (polar_index O.s (by rwa [Fintype.card_fin])).trans (Nat.pow_le_pow_left ?_ _)
  exact Nat.card_le_card_of_injective (front C) fun x y e =>
    congrArg Prod.fst ((front_entry C x).symm.trans ((congrArg (coord C) e).trans (front_entry C y)))

end QIso.Trim


import Supplement.LowPolar.Axis
import Supplement.Recognition.Opposite

/-!
# Detecting a diagonal modulo the center

Two hyperbolic pairs have the same first vector and different
second vectors. When the eigenvalues are distinct, the corresponding
diagonals cannot commute.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

open Subgroup Overlap
variable {O : Model K V}
variable (P : Pair O)

variable {a : Kˣ}

theorem action : ∀ t : Kˣ, ∀ y : K × K, ∀ z : P.part.rest,
    axis P t (P.part.split (y,z)) = P.part.split (((t : K)*y.1,(t⁻¹ : Kˣ)*y.2),z) :=
  fun t y z => evaluate P (scale t) y z

theorem second (a : Kˣ) : axis P a P.v = ((a⁻¹ : Kˣ) : K) • P.v := by
  have u := action P a (0,1) 0
  simp only [Sesqui.Part.apply,show P.part.put = P.put from rfl,
    Pair.put,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_zero,add_zero,
    zero_smul,one_smul,zero_add,mul_zero,mul_one] at u
  exact u

theorem first (a : Kˣ) : axis P a P.u = (a : K) • P.u := by
  have u := action P a (1,0) 0
  simp only [Sesqui.Part.apply,show P.part.put = P.put from rfl,
    Pair.put,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_zero,add_zero,
    zero_smul,one_smul,mul_zero,mul_one] at u
  exact u

theorem line (neq : (a : K) ≠ (a⁻¹ : Kˣ)) {x : V}
    (g : axis P a x = ((a⁻¹ : Kˣ) : K) • x) : ∃ c : K, x = c • P.v := by
  obtain ⟨⟨⟨u,v⟩,w⟩,rfl⟩ := P.part.split.surjective x
  rw [action,←map_smul] at g
  have r := P.part.split.injective g
  have k : (a : K)*u = ((a⁻¹ : Kˣ) : K)*u :=
    congrArg (fun y => y.1.1) r
  have s : u = 0 := by_contra fun h => neq (mul_right_cancel₀ h k)
  have l : w = ((a⁻¹ : Kˣ) : K) • w := congrArg Prod.snd r
  have z : w = 0 := by
    by_contra p
    have e : (1 : K) = ((a⁻¹ : Kˣ) : K) :=
      smul_left_injective K p ((one_smul K w).trans l)
    have b : (1 : Kˣ) = a⁻¹ := Units.ext e
    have t := congrArg Inv.inv b
    rw [inv_one,inv_inv] at t
    exact neq (congrArg Units.val (t.symm.trans b))
  refine ⟨v,?_⟩
  rw [s,z,P.part.apply]
  change (0 : K) • P.u + v • P.v + (0 : V) = _
  rw [zero_smul,zero_add,add_zero]

theorem distinct (Q : Pair O) (u : P.u = Q.u) (v : P.v ≠ Q.v)
    (h : O.s.σ a = (a : K)) (l : axis P a * axis Q a = axis Q a * axis P a) :
    (a : K) = (a⁻¹ : Kˣ) := by
  by_contra n
  have e := DFunLike.congr_fun l Q.v
  rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,second,map_smul] at e
  obtain ⟨c,w⟩ := line Q n e.symm
  have z := (preserve P a h).1 Q.v P.u
  rw [first,w,O.B.scale,O.B.scale_left,u,Q.vu,mul_one] at z
  have j : c = ((a⁻¹ : Kˣ) : K) := by
    apply O.B.σ.injective
    rw [O.twist,Units.val_inv_eq_inv_val,map_inv₀,h]
    rw [O.twist] at z
    exact (eq_inv_of_mul_eq_one_right z)
  rw [j] at w
  obtain ⟨b,t⟩ := line P n w
  have q := Q.vu
  rw [←u,t,O.B.scale_left,P.vu,mul_one] at q
  have m := O.B.σ.injective (q.trans (map_one _).symm)
  rw [m,one_smul] at t
  exact v t.symm

end QIso.Supplement.LowPolar

import Quasigroup.RecoverBlocks
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-! Equal ranks of the two idempotents are both necessary and
sufficient for a conjugacy inside a full endomorphism algebra. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Ranks
open Module LinearMap
universe u v w
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {P Q : End k V}

def unit (a : V ≃ₗ[k] V) : (End k V)ˣ where
  val := a.toLinearMap
  inv := a.symm.toLinearMap
  val_inv := LinearMap.ext (fun x => a.apply_symm_apply x)
  inv_val := LinearMap.ext (fun x => a.symm_apply_apply x)

def equiv (a : (End k V)ˣ) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinear a.val a⁻¹.val (Units.mul_inv a) (Units.inv_mul a)

def split (h : IsIdempotentElem P) : (LinearMap.range P × LinearMap.ker P) ≃ₗ[k] V :=
  Submodule.prodEquivOfIsCompl _ _ h.isCompl

theorem projects (h : IsIdempotentElem P) (x : LinearMap.range P) (y : LinearMap.ker P) :
    P (split h (x,y)) = split h (x,0) := by
  change P (x.val+y.val) = x.val+0
  rw [map_add,h.mem_range_iff.mp x.property,LinearMap.mem_ker.mp y.property]

theorem necessary (a : (End k V)ˣ) (h : P*a.val = a.val*Q) :
    finrank k (LinearMap.range P) = finrank k (LinearMap.range Q) := by
  have eq : Submodule.map (equiv a).toLinearMap (LinearMap.range Q) = LinearMap.range P := by
    ext z
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨a.val x,congrArg (fun t : End k V => t x) h⟩
    rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := (equiv a).surjective x
    exact ⟨_,⟨y,rfl⟩,(congrArg (fun t : End k V => t y) h).symm⟩
  exact ((equiv a).ofSubmodules _ _ eq).finrank_eq.symm

variable [FiniteDimensional k V]

theorem criterion (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) :
    (∃ a : (End k V)ˣ, P*a.val = a.val*Q) ↔
      finrank k (LinearMap.range P) = finrank k (LinearMap.range Q) := by
  refine ⟨fun ⟨a,h⟩ => necessary a h,?_⟩
  intro eq
  have ke : finrank k (ker Q) = finrank k (ker P) := by
    have l := P.finrank_range_add_finrank_ker
    have r := Q.finrank_range_add_finrank_ker
    omega
  let X := LinearEquiv.ofFinrankEq _ _ eq.symm
  let Y := LinearEquiv.ofFinrankEq _ _ ke
  let e := (split hq).symm.trans ((X.prodCongr Y).trans (split hp))
  refine ⟨unit e,LinearMap.ext ?_⟩
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (split hq).surjective z
  change P (e (split hq (x,y))) = e (Q (split hq (x,y)))
  simp only [e,projects,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.prodCongr_apply,map_zero]

end QIso.Congruence.Ranks

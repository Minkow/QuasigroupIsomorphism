import Quasigroup.TensorFallback
import Quasigroup.AffineQuotient

/-! The simultaneous image of the two actions. The original
coefficient group is an elementary abelian group by the section
relation. Removing the joint kernel costs only its translation
image on that group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module Short
attribute [local instance] diagonal
universe u v w
variable {p : ℕ} [Fact p.Prime]

namespace Problem
variable (Q : Problem.{u,v,w} p)

theorem exponent (v : Q.M) : p • v = 0 := by
  obtain ⟨z,h⟩ := Q.R.onto v
  have t := Q.R.nsmul h p
  have e : p • z = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
  rw [e] at t
  exact Q.R.unique t Q.R.zero

def coefficients := AddCommGroup.zmodModule Q.exponent

theorem dimension : letI := Q.coefficients
    finrank (ZMod p) Q.M ≤ Q.a*Q.b := by
  letI := Q.coefficients
  letI : FiniteDimensional (ZMod p) Q.M := Module.Finite.of_finite
  have e := Q.coefficientSize
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card] at e
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp e

def both := (SmallSlot.action Q.G Q.X).prod (SmallSlot.action Q.G Q.Y)
abbrev Joint := Q.both.range
abbrev projection := Q.both.rangeRestrict

theorem onto : Function.Surjective Q.projection := Q.both.rangeRestrict_surjective

instance finiteJoint : Finite Q.Joint := Finite.of_surjective Q.projection Q.onto

theorem fixed {g : Q.G} (h : g ∈ Q.projection.ker) :
    (∀ x : Q.X, g • x = x) ∧ ∀ y : Q.Y, g • y = y := by
  have a : Q.both g = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp h)
  exact ⟨fun x => DFunLike.congr_fun (congrArg Prod.fst a) x,
    fun y => DFunLike.congr_fun (congrArg Prod.snd a) y⟩

theorem quiet : Patch.Quiet Q.projection Q.M := by
  refine ⟨Q.onto,?_⟩
  intro g hg v
  obtain ⟨z,h⟩ := Q.R.onto v
  have e : g • z = z := by
    clear h
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero]
    | tmul x y => rw [pure,(Q.fixed hg).1,(Q.fixed hg).2]
    | add x y hx hy => rw [smul_add,hx,hy]
  have k := Q.R.equiv g h
  rw [e] at k
  exact Q.R.unique k h

abbrev translations := Q.quiet.image Q.P
abbrev descent := Q.quiet.reduce Q.P
abbrev target : Q.M →+ (Q.M ⧸ Q.translations) := QuotientAddGroup.mk' _

theorem projection_list (s : Q.Input) : groupOf (s.val.map Q.projection) = ⊤ := by
  have e : {x | x ∈ s.val.map Q.projection} = Q.projection '' {g | g ∈ s.val} :=
    Set.ext fun _ => List.mem_map
  rw [groupOf,e,← MonoidHom.map_closure]
  change (groupOf s.val).map Q.projection = ⊤
  rw [s.property,← MonoidHom.range_eq_map]
  exact MonoidHom.range_eq_top.mpr Q.onto

end Problem
end QIso.Tensor

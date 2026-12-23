import Quasigroup.TwinProjectiveCore
import Quasigroup.JointClassicalSolver

/-! On an irreducible finite module the additive centralizer is commutative. Any nonzero invariant prime-field pairing gives the actual contragredient equivalence. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

open Twins Invariants BlockTest
open scoped Matrix
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open Frames

namespace NaturalAction
variable {Q} {R : Subgroup Q.Marginal} (pos : 0 < Q.a)
  (irr : ¬ Reducible (Q.preimage R) p Q.X)

abbrev action (R : Subgroup Q.Marginal) := Q.Marginal.subtype.comp R.subtype

def toScalar (z : AddAut Q.X) (h : commuteOn (action R) z) : commuting R :=
  ⟨z.toAddMonoidHom.toZModLinearMap p,fun g x => DFunLike.congr_fun (h g).eq x⟩

include pos irr in
theorem abelian : Twins.commutative (action R) := by
  letI := commuting.field pos irr
  intro u v a b
  have e := mul_comm (toScalar u a) (toScalar v b)
  exact AddEquiv.ext fun x => DFunLike.congr_fun (congrArg Subtype.val e) x

def SelfDual (R : Subgroup Q.Marginal) :=
  ∃ e : Q.X ≃+ Covector p Q.X, ∀ g x, e (action R g x) = dualAction p (action R) g (e x)

include irr in
theorem self_of_fixed {F : BiMatrix Q} (a : PrimeForm.Fixed R F) (b : F ≠ 0) :
    SelfDual R := by
  let d := PrimeForm.dual irr a b
  let e := d.trans (linearize p Q.X (ZMod p)).symm
  refine ⟨e.toAddEquiv,fun g x => AddMonoidHom.ext fun y => ?_⟩
  have m := a _ g.property x (g.val.val.symm y)
  rw [g.val.val.apply_symm_apply] at m
  exact m

include pos irr in
theorem self_of_form (h : FormType R) (A : Q.Anchor) (u : A.R = R)
    (f : Q.Fits m) (x : Q.Base k) (hi : 40*m ≤ k) : SelfDual R := by
  subst R
  let r := A.ready x f (by omega)
  letI := commuting.field x.pos r.simple
  letI := evaluation A.R
  letI : FiniteDimensional (ZMod p) (commuting A.R) := Module.Finite.of_finite
  obtain ⟨O,a⟩ := h.intrinsic A f x hi r
  let τ := Polar.character p (commuting A.R)
  apply self_of_fixed irr (F := projectForm O τ)
  · exact fun g t y z => congrArg τ (a.fixes g t z y)
  exact projected_nonzero O τ (Polar.character_one _ _) pos

end NaturalAction

end QIso.Tensor.Problem

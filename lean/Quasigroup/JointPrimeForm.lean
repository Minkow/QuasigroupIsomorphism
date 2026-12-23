import Quasigroup.JointScalarKernel
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A nonzero invariant prime-field form is nonsingular under the irreducible normal image. Its transforms are read in the commuting field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

namespace PrimeForm
open commuting
variable {B : LinearMap.BilinForm (ZMod p) Q.X}

def Fixed (R : Subgroup Q.Marginal) (B : LinearMap.BilinForm (ZMod p) Q.X) :=
  ∀ (r : Q.Marginal), r ∈ R → ∀ x y, B (r.val x) (r.val y) = B x y

variable (irr : ¬ Reducible (Q.preimage R) p Q.X) (fix : Fixed R B) (nz : B ≠ 0)
include irr fix nz

theorem bijective : Function.Bijective B := by
  have inj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    by_contra lo
    have hi : LinearMap.ker B ≠ ⊤ := by
      intro e
      exact nz (LinearMap.ext fun x => LinearMap.mem_ker.mp
        (show x ∈ LinearMap.ker B from by rw [e]; trivial))
    apply irr
    refine ⟨LinearMap.ker B,?_,lo,hi⟩
    intro g z h
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    let r := Q.singleMap g.val
    have e := fix r g.property z ((r⁻¹).val y)
    rw [back] at e
    exact e.trans (DFunLike.congr_fun (LinearMap.mem_ker.mp h) _)
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank (ZMod p) Q.X = finrank (ZMod p) (Module.Dual (ZMod p) Q.X) from
      Subspace.dual_finrank_eq.symm)).mp inj⟩

def dual (irr : ¬ Reducible (Q.preimage R) p Q.X) (fix : Fixed R B) (nz : B ≠ 0) :
    Q.X ≃ₗ[ZMod p] Module.Dual (ZMod p) Q.X :=
  LinearEquiv.ofBijective B (bijective irr fix nz)

variable (g : Q.Marginal)

def ratio (irr : ¬ Reducible (Q.preimage R) p Q.X) (fix : Fixed R B) (nz : B ≠ 0)
    (g : Q.Marginal) : Lin (ZMod p) Q.X :=
  let f := g.val.toAddMonoidHom.toZModLinearMap p
  (dual irr fix nz).symm.toLinearMap.comp (B.comp f f)

theorem identity (x y : Q.X) : B (ratio irr fix nz g x) y = B (g.val x) (g.val y) :=
  DFunLike.congr_fun ((dual irr fix nz).apply_symm_apply _) y

end PrimeForm

end QIso.Tensor.Problem

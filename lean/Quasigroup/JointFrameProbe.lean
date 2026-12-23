import Quasigroup.JointScalarList
import Quasigroup.CyclicHomTest
import Quasigroup.WittPick

/-! One nonzero invariant prime-field form suffices. Take the first nonzero column in the solution space of a linear system on the supplied generators. -/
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

namespace Frames
open Invariants Parabolic Parabolic.Side Signed
variable {K : Type v} [Field K] [Module K Q.X]
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000

open Polar
variable (O : Model K Q.X)
variable (S : Twins.Generators R)
open BlockTest
abbrev DualMatrix (Q : Problem.{u,v,w} p) := Q.X →ₗ[ZMod p] Covector p Q.X
abbrev BiMatrix (Q : Problem.{u,v,w} p) := LinearMap.BilinForm (ZMod p) Q.X

def dualMaps :=
  letI := normalAction R
  letI := contra (G := R) p Q.X
  letI : Finite (Covector p Q.X) := finite_homs _ _
  letI : FiniteDimensional (ZMod p) (Covector p Q.X) := Module.Finite.of_finite
  solutions p S.list Q.X (Covector p Q.X)

theorem width : (dualMaps S).length = Q.a * Q.a := by
  letI := normalAction R
  letI := contra (G := R) p Q.X
  letI : Finite (Covector p Q.X) := finite_homs _ _
  letI : FiniteDimensional (ZMod p) (Covector p Q.X) := Module.Finite.of_finite
  have d : finrank (ZMod p) (Covector p Q.X) = Q.a :=
    (linearize p Q.X (ZMod p)).finrank_eq.trans Subspace.dual_finrank_eq
  rw [dualMaps,count_solutions,d]

def asForm (f : DualMatrix Q) : BiMatrix Q := (linearize p Q.X (ZMod p)).toLinearMap.comp f

def firstMap := pick (dualMaps S) (fun f => decide (f ≠ 0)) 0

def initial := asForm (firstMap S)

theorem list_iff (f : DualMatrix Q) :
    f ∈ Submodule.span (ZMod p) {z | z ∈ dualMaps S} ↔ PrimeForm.Fixed R (asForm f) := by
  letI := normalAction R
  letI := contra (G := R) p Q.X
  letI : Finite (Covector p Q.X) := finite_homs _ _
  letI : FiniteDimensional (ZMod p) (Covector p Q.X) := Module.Finite.of_finite
  have u := Elimination.complete S.list
    (finBasis (ZMod p) (DualMatrix Q)).equivFun S.generate f
  apply u.trans
  constructor
  · intro e g h x y
    let r : R := ⟨g,h⟩
    change f (r • x) (r • y) = f x y
    rw [e r x,contra_apply,inv_smul_smul]
  intro h r x
  apply AddMonoidHom.ext
  intro y
  have m := h _ r.property x (r⁻¹ • y)
  change f (r • x) (r • r⁻¹ • y) = f x (r⁻¹ • y) at m
  rw [smul_inv_smul] at m
  exact m

theorem hits (F : BiMatrix Q) (fixed : PrimeForm.Fixed R F) (nz : F ≠ 0) :
    PrimeForm.Fixed R (initial S) ∧ initial S ≠ 0 := by
  let e := linearize p Q.X (ZMod p)
  let g : DualMatrix Q := e.symm.toLinearMap.comp F
  have eq : asForm g = F := LinearMap.ext fun x => e.apply_symm_apply (F x)
  have a := (list_iff S g).mpr (eq.symm ▸ fixed)
  have h : ∃ t ∈ dualMaps S, decide (t ≠ 0) = true := by
    by_contra! n
    have z : Submodule.span (ZMod p) {z | z ∈ dualMaps S} ≤ ⊥ :=
      Submodule.span_le.mpr (fun z u => (Submodule.mem_bot _).mpr (by simpa using n z u))
    have b := (Submodule.mem_bot _).mp (z a)
    exact nz (eq.symm.trans (by rw [b]; rfl))
  obtain ⟨u,d⟩ := picked (dualMaps S) (fun f => decide (f ≠ 0)) 0 h
  refine ⟨(list_iff S _).mp (Submodule.subset_span u),fun z => of_decide_eq_true d ?_⟩
  exact LinearMap.ext fun x => e.injective
    ((LinearMap.congr_fun z x).trans (map_zero e).symm)

end Frames

end QIso.Tensor.Problem

import Quasigroup.SectionSums
import Mathlib.Algebra.Group.Subgroup.Finite

/-! Solve a cocycle on commuting factors. The correction for the
next factor is taken in the fixed space of all preceding factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing Gluing.Patch Tensor
universe u v w d
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {W : Type w} [AddCommGroup W] [DistribMulAction G W]

universe i t
variable {I : Type i} [DecidableEq I] {H : I → Type t} [∀ j, Group (H j)]

namespace AllSections

def Along (p : ℕ) {B : Type t} [Group B] (σ : B →* G)
    (V : Type v) [AddCommGroup V] [DistribMulAction G V] :=
  letI := DistribMulAction.compHom V σ
  AllSections.{t,v,d} p B V

variable {B : Type t} [Group B] (σ : B →* G)

def restricted (R : Section G V W) :
    letI := DistribMulAction.compHom V σ
    letI := DistribMulAction.compHom W σ
    Section B V W := by
  letI := DistribMulAction.compHom V σ
  letI := DistribMulAction.compHom W σ
  exact ⟨R.rel,R.zero,R.sub,fun b => R.equiv (σ b),R.unique,R.onto⟩

def onMap (P : Patch G W) : letI := DistribMulAction.compHom W σ
    Patch B W := by
  letI := DistribMulAction.compHom W σ
  exact fromFunction (fun b => P.error (σ b)) (fun a b => by
    dsimp only
    rw [map_mul,P.cocycle]
    rfl)

theorem onMap_error (P : Patch G W) (b : B) :
    letI := DistribMulAction.compHom W σ
    (onMap σ P).error b = P.error (σ b) := by
  letI := DistribMulAction.compHom W σ
  exact fromFunction_value _ _ _

theorem on_subspace [Module (ZMod p) W] [Finite W] (R : Section G V W)
    (good : Along.{u,v,w,t} p σ V)
    (P : Patch G W) (D : AddSubgroup W)
    (stable : ∀ b, ∀ x ∈ D, σ b • x ∈ D)
    (inside : ∀ b, P.error (σ b) ∈ D) :
    ∃ z ∈ D, ∀ b, P.error (σ b) = σ b • z - z := by
  letI := DistribMulAction.compHom V σ
  letI := DistribMulAction.compHom W σ
  letI : Module (ZMod p) D := AddCommGroup.zmodModule (by
    intro x
    apply Subtype.ext
    change p • x.val = (0 : W)
    rw [←Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul])
  have inv : InvariantUnder B D := stable
  have h : letI := Section.subAction inv; HOneZero B D := by
    letI := Section.subAction inv
    exact good ((restricted σ R).trans (Section.subspace inv))
  obtain ⟨z,hz,e⟩ := solve_inside inv (onMap σ P) (fun b => (onMap_error σ P b).symm ▸ inside b) h
  exact ⟨z,hz,fun b => (onMap_error σ P b).symm.trans (e b)⟩

end AllSections
end QIso.BlockTest

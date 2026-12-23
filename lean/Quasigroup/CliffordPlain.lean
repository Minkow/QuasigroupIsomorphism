import Quasigroup.CliffordRow

/-! Any two ordinary prime-field modules can be inserted as tensor marginals. The section is equality and the cocycle is identically zero. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

open scoped TensorProduct
attribute [local instance] Tensor.diagonal
variable [Finite G] [DistribMulAction G V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V]

def plain (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G]
    (V U : Type v) [AddCommGroup V] [AddCommGroup U]
    [Module (ZMod p) V] [Module (ZMod p) U]
    [FiniteDimensional (ZMod p) V] [FiniteDimensional (ZMod p) U]
    [DistribMulAction G V] [DistribMulAction G U] : Problem.{u,v,v} p where
  G := G
  X := V
  Y := U
  M := V ⊗[ZMod p] U
  R := {
    rel := Eq
    zero := rfl
    sub := fun h k => congrArg₂ (· - ·) h k
    equiv := fun g {_ _} h => congrArg (g • ·) h
    unique := fun h k => h.symm.trans k
    onto := fun y => ⟨y,rfl⟩ }
  P := {
    legal := fun _ x => x = 0
    unique := fun _ => ⟨0,rfl,fun _ e => e⟩
    combine := fun _ _ _ _ h k => by simp [h,k] }

theorem plain_irr : (plain p G V V).Irreducible ↔
    ¬ Reducible (⊤ : Subgroup G) p V := Iff.rfl

theorem plain_size : (plain p G V V).a = finrank (ZMod p) V := rfl

theorem plain_image : (plain p G V V).Marginal = (SmallSlot.action G V).range := rfl

end QIso.Clifford


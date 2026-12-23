import Quasigroup.CliffordStable
import Quasigroup.CliffordFilter

/-! A precise interface between the primitive classification hypothesis and a genuine embedded representation. All dimensions, faithfulness and characteristic data are derived from the embedding. -/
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

variable {N : Subgroup Q.Marginal}

structure Embedded (N : Subgroup Q.Marginal) where
  U : Type v
  [add : AddCommGroup U]
  [module : Module (ZMod p) U]
  [nz : Nontrivial U]
  act : N →* AddAut U
  inc : U →+ Q.X
  inj : Function.Injective inc
  eqn : ∀ g x, inc (act g x) = action N g (inc x)

attribute [instance] Embedded.add Embedded.module Embedded.nz

theorem witness (h : Constituent N) :
    ∃ E : Embedded N, LinearCopy E.act ∨ FormCopy E.act ∨ AltCopy E.act := by
  obtain ⟨U,a,m,n,ρ,f,i,t,w⟩ := h
  exact ⟨⟨U,ρ,f,i,t⟩,w⟩

namespace Embedded
variable (E : Embedded N)

instance finite : Finite E.U := Finite.of_injective E.inc E.inj
instance bounded {K : Type t} [Field K] [Module K E.U] : FiniteDimensional K E.U :=
  Module.Finite.of_finite

theorem dimension : finrank (ZMod p) E.U ≤ Q.a :=
  LinearMap.finrank_le_finrank_of_injective (f := E.inc.toZModLinearMap p) E.inj

theorem stable (g : N) (x : Q.X) (m : x ∈ E.inc.range) :
    Q.Marginal.subtype g.val x ∈ E.inc.range := by
  obtain ⟨u,rfl⟩ := m
  exact ⟨_,E.eqn g u⟩

theorem nonzero : E.inc.range ≠ ⊥ := by
  obtain ⟨u,z⟩ := exists_ne (0 : E.U)
  intro e
  have k : E.inc u ∈ E.inc.range := ⟨u,rfl⟩
  rw [e,AddSubgroup.mem_bot] at k
  exact z (E.inj (k.trans (map_zero _).symm))

theorem faithful [N.Normal] (i : Q.Irreducible) (a : Primitive Q) :
    Function.Injective E.act := by
  haveI : Nontrivial Q.X := E.inj.nontrivial
  intro g h eq
  apply detects E.stable (marginal_irr i) (marginal_prim a) Q.Marginal.subtype_injective
    E.nonzero
  rintro _ ⟨x,rfl⟩
  exact (E.eqn g x).symm.trans ((congrArg E.inc (DFunLike.congr_fun eq x)).trans (E.eqn h x))

end Embedded

end QIso.Clifford


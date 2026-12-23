import Quasigroup.CliffordNoCoinvariants
import Quasigroup.CliffordBasis

/-! Diagonal adjustment works on the supplied constituent without requiring absolute, extension-field or prime-field simplicity. -/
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

namespace Embedded
variable (E : Embedded N) {K : Type v} [Field K] [Module K E.U]
open Polar.Symmetry

variable [N.Normal] [Nontrivial N] (i : Q.Irreducible) (a : Primitive Q)

include i a in
theorem vanishes {A : Type t} [AddCommGroup A] (f : E.U →+ A)
    (s : ∀ n x, f (E.act n x) = f x) (x : E.U) : f x = 0 := by
  haveI : Nontrivial Q.X := E.inj.nontrivial
  let D := f.ker.map E.inc
  have b : D ≤ E.inc.range := by
    rintro _ ⟨y,_,rfl⟩
    exact ⟨_,rfl⟩
  have sh (n : N) (y : Q.X) (h : y ∈ E.inc.range) : Q.Marginal.subtype n.val y - y ∈ D := by
    obtain ⟨y,rfl⟩ := h
    exact ⟨E.act n y-y, AddMonoidHom.mem_ker.mpr (by rw [map_sub,s,sub_self]),
      by rw [map_sub,E.eqn]; rfl⟩
  obtain ⟨y,m,e⟩ := no_trivial E.stable (marginal_irr i) (marginal_prim a)
    Q.Marginal.subtype_injective D b sh (E.inc x) ⟨x,rfl⟩
  exact E.inj e ▸ AddMonoidHom.mem_ker.mp m

include i a in
theorem balanced (B : Sesqui.Form K E.U)
    (s : ∀ n x y, B (E.act n x) (E.act n y) = B x y) :
    ∀ x, obstruction B x = 0 :=
  E.vanishes i a _ (fun n x => congrArg (QuotientAddGroup.mk' (values B)) (s n x x))

end Embedded

end QIso.Clifford


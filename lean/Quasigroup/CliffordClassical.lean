import Quasigroup.CliffordBalanced

/-! The precise group sitting on an embedded module. Perfection upgrades the two one-sided classification inclusions to equality. -/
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

def isometries {K X : Type v} [Field K] [AddCommGroup X] [Module K X] (O : Polar.Model K X) :
    Subgroup (X ≃ₗ[K] X) where
  carrier := {g | isometry O.B O.q g}
  one_mem' := ⟨fun _ _ => rfl,fun _ => rfl⟩
  mul_mem' {g h} u w :=
    ⟨fun x y => (u.1 (h x) (h y)).trans (w.1 x y),fun x => (u.2 (h x)).trans (w.2 x)⟩
  inv_mem' {g} u := by
    refine ⟨fun x y => ?_,fun x => ?_⟩
    · simpa only [LinearEquiv.apply_symm_apply] using (u.1 (g.symm x) (g.symm y)).symm
    simpa only [LinearEquiv.apply_symm_apply] using (u.2 (g.symm x)).symm

def classical (s : E.Over K) : Prop :=
  (E.aut s).range = LinearEquiv.det.ker ∨
    ∃ O : Polar.Model K E.U, (E.aut s).range = ⁅isometries O,isometries O⁆

variable {E} {s : E.Over K}

theorem perfect_image (q : Quasi N) (s : E.Over K) :
    ⁅(E.aut s).range,(E.aut s).range⁆ = (E.aut s).range := by
  simpa only [map_commutator,←MonoidHom.range_eq_map] using congrArg (Subgroup.map (E.aut s)) q.perfect

theorem exact_linear (q : Quasi N) (s : E.Over K)
    (u : ∀ f : Module.End K E.U, LinearMap.det f = 1 → ∃ g, ∀ x, f x = E.act g x) :
    (E.aut s).range = LinearEquiv.det.ker := by
  apply le_antisymm
  · rw [←perfect_image q s]
    apply Subgroup.commutator_le.mpr
    intro g _ h _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  intro g m
  obtain ⟨h,e⟩ := u g.toLinearMap (by rw [←LinearEquiv.coe_det,MonoidHom.mem_ker.mp m]; rfl)
  exact ⟨h,LinearEquiv.ext fun x => (e x).symm⟩

theorem exact_form (q : Quasi N) (s : E.Over K) (O : Polar.Model K E.U)
    (h : ∀ g x y, O.B (E.act g x) (E.act g y) = O.B x y)
    (r : ∀ g x, O.q (E.act g x) = O.q x)
    (u : ∀ f g, isometry O.B O.q f → isometry O.B O.q g → ∃ n, ∀ x, E.act n x = ⁅f,g⁆ x) :
    (E.aut s).range = ⁅isometries O,isometries O⁆ := by
  have m : (E.aut s).range ≤ isometries O := by
    rintro _ ⟨g,rfl⟩
    exact ⟨h g,r g⟩
  apply le_antisymm
  · exact (perfect_image q s).ge.trans (Subgroup.commutator_mono m m)
  apply Subgroup.commutator_le.mpr
  intro f a g b
  obtain ⟨n,e⟩ := u f g a b
  exact ⟨n,LinearEquiv.ext e⟩

end Embedded

end QIso.Clifford


import Quasigroup.CliffordComponents

/-! The internal direct sum gives an external product with coordinates of one common type. Support in one coordinate is equivalent to membership in the corresponding isotypic component. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

namespace Motion
variable (A : Motion G R V) {S T : Submodule R V}

variable (S : Submodule R V)

variable (h : A.Irreducible) (c : S ∈ isotypicComponents R V)
  [Fintype (A.Positions S)]

def chart : V ≃ₗ[R] (∀ i, A.cells S i) :=
  (((A.independent S c).linearEquiv (A.whole S h c)).symm).trans
    (DirectSum.linearEquivFunOnFintype _ _ _)

theorem entry {x : V} (i j : A.Positions S) (m : x ∈ A.cells S i) :
    A.chart S h c x j = (DFinsupp.single (β := fun j => ↥(A.cells S j)) i ⟨x,m⟩) j := by
  unfold chart
  rw [LinearEquiv.trans_apply,iSupIndep.linearEquiv_symm_apply _ _ m]
  rfl

theorem from_cell {x : V} (i : A.Positions S) (m : x ∈ A.cells S i) :
    ∀ j, j ≠ i → A.chart S h c x j = 0 := by
  intro j e
  rw [A.entry S h c i j m,DFinsupp.single_eq_of_ne e]

theorem to_cell {x : V} (i : A.Positions S) (m : ∀ j, j ≠ i → A.chart S h c x j = 0) :
    x ∈ A.cells S i := by
  let u := A.chart S h c x i
  have e : A.chart S h c u.val = A.chart S h c x := by
    funext j
    by_cases d : j = i
    · subst j
      rw [A.entry S h c i i u.property,DFinsupp.single_eq_same]
    rw [m _ d,A.from_cell S h c i u.property _ d]
  exact (A.chart S h c).injective e ▸ u.property

def uniform : V ≃+ (A.Positions S → S) :=
  (A.chart S h c).toAddEquiv.trans (AddEquiv.piCongrRight (A.back S))

theorem support (x : V) (i : A.Positions S) :
    (∀ j, j ≠ i → A.uniform S h c x j = 0) ↔ x ∈ A.cells S i := by
  have e (j : A.Positions S) : A.uniform S h c x j = 0 ↔ A.chart S h c x j = 0 :=
    (A.back S j).map_eq_zero_iff
  simp only [e]
  exact ⟨A.to_cell S h c i,A.from_cell S h c i⟩

end Motion

end QIso.Clifford


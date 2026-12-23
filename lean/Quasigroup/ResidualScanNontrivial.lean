import Quasigroup.ResidualScanRefresh
import Quasigroup.ResidualScanTest
import Quasigroup.SolubleRestriction

/-! Only a genuinely non-soluble action on the positions needs the large-factor interface. Such an action forces a nonempty list of retained rows. -/
set_option autoImplicit false
namespace QIso.ResidualScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts
universe u v
variable {G J : Type u} [Group G] [Group J] {I : Type u}
    (D : I → Input G) (f : J →* G)
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 950000

open Isolation QuotientScan
variable {c d z L B M : ℕ} [Finite G] [Fintype I]
set_option maxHeartbeats 1480000

variable {Z : QuotientScan.Result G} (w : Separated D Z d z L)
    {X : Type u} [Finite X] (τ : Z.J →* Equiv.Perm X)
    {p b : ℕ}

theorem from_image {V : Type u} [Group V] {P : Type u} [Group P] (f : V →* P)
    (sol : IsSolvable f.ker) (a : IsSolvable f.range) : IsSolvable V := by
  refine solvable_of_ker_le_range f.ker.subtype f.rangeRestrict ?_
  intro x hx
  have m : x ∈ f.ker :=
    MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
  exact ⟨⟨x,m⟩,rfl⟩

omit [Finite G] [Finite X] [Fintype I] in
include w in
theorem active (n : ¬ IsSolvable τ.range) :
    Nontrivial Z.data.view.range := by
  by_contra! h
  have a : IsSolvable Z.data.view.range := by infer_instance
  haveI := from_image _ w.soluble a
  exact n (solvable_of_surjective τ.rangeRestrict_surjective)

omit [Finite G] [Finite X] [Fintype I] in
include w in
theorem live_rows (n : ¬ IsSolvable τ.range) :
    ∃ E : ∀ i, (D i).Answer (rankCut d z),
    ∃ v : Z.J = Isolation.joint (projections D E),
      Nonempty (PrimeCuts.rows D E) ∧
      ∃ e : Z.data.view.range ≃* (∀ i : PrimeCuts.rows D E, component D E i.1 i.2),
        ∀ x : Z.J, e (Z.data.view.rangeRestrict x) =
          PrimeCuts.map D E (Subgroup.inclusion v.le x) := by
  obtain ⟨E,v,e,h⟩ := w.model
  refine ⟨E,v,?_,e,h⟩
  obtain ⟨a,b,ne⟩ := active D w τ n
  by_contra! y
  exact ne (e.injective (funext fun i => isEmptyElim i))

end QIso.ResidualScan


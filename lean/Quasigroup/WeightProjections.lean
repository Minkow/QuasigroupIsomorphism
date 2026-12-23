import Quasigroup.IndexWeight

/-!
# Subdirect products with multiplicities

At an elimination step the next projection comes from a normal
subgroup of the old domain. Only normal monotonicity is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Finset Subgroup
universe u v
variable {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]
    {I : Type v} {F : I → Type u} [∀ i, Group (F i)] [∀ i, Finite (F i)]

namespace Weight

def Positive (w : Weight.{u}) := ∀ (G : Type u) [Group G] [Finite G], 0 ≤ w.total G

variable {w : Weight.{u}}

theorem normal (h : Positive w) (N : Subgroup G) [N.Normal] :
    w.total N ≤ w.total G := by
  have e := w.extension (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  rw [QuotientGroup.ker_mk'] at e
  rw [e]
  exact le_add_of_nonneg_right (h _)

theorem image (w : Weight.{u}) (f : G →* H) :
    w.total G = w.total f.ker + w.total f.range := by
  have h := w.extension f.rangeRestrict f.rangeRestrict_surjective
  rwa [MonoidHom.ker_rangeRestrict] at h

omit [Finite G] in
theorem projected (h : Positive w) (f : G →* H) (N : Subgroup G) [N.Normal] :
    w.total (f.comp N.subtype).range ≤ w.total f.range := by
  let A := N.map f.rangeRestrict
  haveI : A.Normal := (inferInstance : N.Normal).map _ f.rangeRestrict_surjective
  let j := f.range.subtype.comp A.subtype
  have eq : j.range = (f.comp N.subtype).range := by
    rw [MonoidHom.range_comp,range_subtype,MonoidHom.range_comp,range_subtype]
    exact Subgroup.map_map _ _ _
  have h₁ := w.congr (MonoidHom.ofInjective (f.range.subtype_injective.comp A.subtype_injective)
    (f := j))
  exact (le_of_eq ((w.congr (MulEquiv.subgroupCongr eq.symm)).trans h₁.symm)).trans (normal h _)

theorem subdirect (h : Positive w) (S : Finset I) (f : ∀ i, G →* F i)
    (joint : ∀ x, (∀ i ∈ S, f i x = 1) → x = 1) :
    w.total G ≤ ∑ i ∈ S, w.total (f i).range := by
  induction S using Finset.induction_on generalizing G with
  | empty =>
    haveI : Subsingleton G := ⟨fun x y =>
      (joint x (by simp)).trans (joint y (by simp)).symm⟩
    exact le_of_eq ((w.series G).trivial.trans sum_empty.symm)
  | @insert i S hi ih =>
    have bound := ih (fun j => (f j).comp (f i).ker.subtype) (by
      intro x hx
      apply Subtype.ext
      apply joint
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact x.property
      · exact hx j hj)
    rw [w.image (f i),sum_insert hi,add_comm]
    exact add_le_add le_rfl (bound.trans (sum_le_sum fun j _ => projected h _ _))

end Weight

theorem omega_positive : omegaWeight.{u}.Positive := fun _ _ _ => omega_nonneg _
theorem index_positive : indexWeight.{u}.Positive := fun _ _ _ => index_compare.1

end QIso.Factors

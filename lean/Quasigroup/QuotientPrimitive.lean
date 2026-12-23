import Quasigroup.BlockQuotient
import Quasigroup.PermBlocks

/-! A proper coarsening of the action on the labels pulls back to
a strict proper coarsening of the relation on the original points.
A nontrivial image is therefore primitive. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
variable [DecidableEq X] {S : List G} {D : Finset X} {R : Finset (X × X)}

open Equiv MulAction Factors Overlap

def pull {Y : Type w} (f : Label D R → Y) :=
  (D ×ˢ D).filter fun z =>
    ∃ x y : ↥D, (x.val,y.val) = z ∧ f (label R x) = f (label R y)

theorem pull_eq {Y : Type w} (f : Label D R → Y) (x y : ↥D) :
    (x.val,y.val) ∈ pull f ↔ f (label R x) = f (label R y) := by
  constructor
  · intro h
    obtain ⟨a,b,e,w⟩ := (mem_filter.mp h).2
    obtain ⟨ax,by'⟩ := Prod.mk.inj e
    rwa [show a = x from Subtype.ext ax,show b = y from Subtype.ext by'] at w
  exact fun h => mem_filter.mpr ⟨mem_product.mpr ⟨x.property,y.property⟩,x,y,rfl,h⟩

namespace Division
variable (p : Division S D R)
include p

theorem pull_part {Y : Type w} (f : Label D R → Y)
    (track : ∀ g : groupOf S, ∀ a b, f a = f b → f (p.action g a) = f (p.action g b)) :
    Partition S D (pull f) := by
  have sub : pull f ⊆ D ×ˢ D := filter_subset _ _
  refine ⟨sub,fun x m => (pull_eq f ⟨x,m⟩ _).mpr rfl,?_,?_,?_⟩
  · intro x y m
    obtain ⟨hx,hy⟩ := mem_product.mp (sub m)
    exact (pull_eq f ⟨y,hy⟩ ⟨x,hx⟩).mpr ((pull_eq f _ _).mp m).symm
  · intro x y z m n
    obtain ⟨hx,hy⟩ := mem_product.mp (sub m)
    have hz := (mem_product.mp (sub n)).2
    exact (pull_eq f ⟨x,hx⟩ ⟨z,hz⟩).mpr (((pull_eq f _ ⟨y,hy⟩).mp m).trans ((pull_eq f _ _).mp n))
  intro g hg x y m
  obtain ⟨hx,hy⟩ := mem_product.mp (sub m)
  apply (pull_eq f (p.point ⟨g,hg⟩ ⟨x,hx⟩) (p.point ⟨g,hg⟩ ⟨y,hy⟩)).mpr
  rw [← p.action_label,←p.action_label]
  exact track _ _ _ ((pull_eq f _ _).mp m)

theorem maximal_quotient {Y : Type w} [Nontrivial Y] (f : Label D R → Y)
    (onto : Function.Surjective f)
    (track : ∀ g : groupOf S, ∀ a b, f a = f b → f (p.action g a) = f (p.action g b)) :
    Function.Injective f := by
  have proper : Proper S D (pull f) := by
    refine ⟨p.pull_part _ track,fun eq => ?_⟩
    obtain ⟨a,b,n⟩ := exists_pair_ne Y
    obtain ⟨A,rfl⟩ := onto a
    obtain ⟨B,rfl⟩ := onto b
    obtain ⟨x,rfl⟩ := represented A
    obtain ⟨y,rfl⟩ := represented B
    exact n ((pull_eq f _ _).mp (eq.symm ▸ mem_product.mpr ⟨x.property,y.property⟩))
  have sub : R ⊆ pull f := by
    rintro ⟨x,y⟩ h
    let a : ↥D := ⟨x,p.left h⟩
    let b : ↥D := ⟨y,p.right h⟩
    exact (pull_eq f a b).mpr (congrArg f ((p.same a b).mpr h))
  intro A B e
  obtain ⟨x,rfl⟩ := represented A
  obtain ⟨y,rfl⟩ := represented B
  apply (p.same _ _).mpr
  exact (p.largest _ proper sub) ▸ (pull_eq f x y).mpr e

theorem primitive_if_moves [Nontrivial p.action.range] :
    IsPreprimitive p.action.range (Label D R) := by
  by_contra h
  obtain ⟨Y,fy,q,m,less⟩ := partition_of_nonprimitive h
  letI : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp m
  apply less.not_ge
  apply Fintype.card_le_of_injective q.q
  refine p.maximal_quotient q.q q.onto ?_
  intro g a b e
  have t := q.equiv (p.action.rangeRestrict g) a
  rw [e,←q.equiv] at t
  exact t

end Division
end QIso.Soluble

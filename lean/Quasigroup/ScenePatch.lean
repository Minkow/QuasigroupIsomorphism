import Quasigroup.ModelTransfer

/-! Convert the model of a small nondegenerate support to a patch.
Finiteness, commutativity and the full span test are consequences. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene
open Finset Projective
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    {D : R.Scene h r n} {P : Finset X} {S : Finset D.joint.Dot} {a : D.joint.Dot}

theorem points_closed (sub : S ⊆ D.pointsOn P) (e : D.joint.simpleRank.Has S a) :
    a ∈ D.pointsOn P := by
  rw [simple_has] at e
  apply mem_filter.mpr
  refine ⟨mem_univ _,a.live,e.replace ?_⟩
  intro c hc
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  exact (mem_filter.mp (sub hb)).2.2

namespace Model
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (F : D.Model P K V)

theorem cover_dots (x : V) (h : x ≠ 0) :
    ∃ a ∈ D.pointsOn P, ∃ k : K, k • F.f a.repr = x := by
  obtain ⟨c,hc,k,e⟩ := F.covers _ h
  let a := D.joint.dot c hc.1
  have ha := D.at_point hc
  obtain ⟨l,eq⟩ := (F.single (mem_filter.mp ha).2 hc).mp (D.joint.dot_link hc.1).yx
  exact ⟨a,ha,k*l,by rw [mul_smul,eq,e]⟩

variable [FiniteDimensional K V]

theorem span_dots (small : P.card ≤ r) (sub : S ⊆ D.pointsOn P) (ha : a ∈ D.pointsOn P) :
    D.joint.simpleRank.Has S a ↔ F.f a.repr ∈ coord K (fun y : D.joint.Dot => F.f y.repr) S := by
  have on : ∀ x ∈ S.image Dot.repr, D.InFlat P x := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (sub hd)).2
  rw [simple_has,F.span_test small on (mem_filter.mp ha).2,coord,coe_image,Set.image_image]
  rfl

def asPatch [Fintype K] (A : D.Seeds) (small : P.card ≤ r) (base : A.fixed ⊆ D.pointsOn P) :
    Patch A.frame where
  K := K
  V := V
  area := D.pointsOn P
  frame := base
  closed := points_closed
  f d := F.f d.repr
  nz _ ha := F.nz _ (mem_filter.mp ha).2
  covers := F.cover_dots
  span _ sub _ ha := F.span_dots small sub ha

end Model
namespace Seeds
variable (A : D.Seeds)

theorem patch (vy : VeblenYoung.{u}) (wide : 10 ≤ r) (covered : S ⊆ D.roots) (small : S.card ≤ 6) :
    ∃ F : Patch A.frame, S ⊆ F.area := by
  obtain ⟨P,cost,high,on⟩ := A.support_lift covered small
  obtain ⟨K,k,V,g,m,⟨F⟩⟩ := D.model_exists vy (cost.trans wide) high
  obtain ⟨x,hx,y,hy,ab⟩ := input_pair high
  haveI : Finite K := F.scalars_finite hx hy ab
  haveI : Finite V := F.vectors_finite hx hy ab
  letI : Fintype K := Fintype.ofFinite K
  letI : Field K := littleWedderburn K
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have inside : A.fixed ∪ S ⊆ D.pointsOn P := fun a ha =>
    mem_filter.mpr ⟨mem_univ _,on a ha⟩
  exact ⟨F.asPatch A (cost.trans wide) (subset_union_left.trans inside),
    subset_union_right.trans inside⟩

def world (vy : VeblenYoung.{u}) (wide : 10 ≤ r) : World A.frame where
  O := D.roots
  fixed := A.roots
  patches _ := A.patch vy wide

end Seeds
end QIso.Geometry.Rank.Scene

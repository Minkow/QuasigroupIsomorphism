import Quasigroup.SceneFrame

/-! Exact external coordinatization hypothesis. It quantifies over
finite simple point sets, without reference to the completion, codes,
quasigroups, closure algorithm or additive word test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v

structure PointSpace {Y : Type v} [DecidableEq Y] (N : Rank Y) (S : Finset Y) : Prop where
  live : ∀ a ∈ S, ¬N.Has ∅ a
  simple : ∀ a ∈ S, ∀ b ∈ S, N.Has {a} b → a = b
  dimension : 4 ≤ N.r S
  third : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ c ∈ S, N.Interior ∅ a b c
  plane : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → c ≠ d → N.r {a,b,c,d} ≤ 3 → ∃ e ∈ S, N.Has {a,b} e ∧ N.Has {c,d} e

structure LineModel {Y : Type v} [DecidableEq Y] (N : Rank Y) (S : Finset Y) where
  K : Type
  [ringK : DivisionRing K]
  V : Type
  [groupV : AddCommGroup V]
  [moduleV : Module K V]
  f : Y → V
  nz : ∀ a ∈ S, f a ≠ 0
  covers : ∀ v : V, v ≠ 0 → ∃ a ∈ S, ∃ k : K, k • f a = v
  line : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, N.Has {a,b} c ↔
    f c ∈ Submodule.span K ({f a,f b} : Set V)

attribute [instance] LineModel.ringK LineModel.groupV LineModel.moduleV

def VeblenYoung : Prop :=
  ∀ {Y : Type v} [DecidableEq Y] (N : Rank Y) (S : Finset Y),
    PointSpace N S → Nonempty (LineModel N S)

namespace Rank.Scene
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    (D : R.Scene h r n) {P : Finset X} {a b : D.joint.Dot} {c : R.Code h r}

def pointsOn (P : Finset X) : Finset D.joint.Dot :=
  univ.filter fun a => D.InFlat P a.repr

theorem at_point (h : D.InFlat P c) : D.joint.dot c h.1 ∈ D.pointsOn P :=
  mem_filter.mpr ⟨mem_univ _,(D.same_flat (D.joint.dot_link h.1)).mp h⟩

theorem points_rank (small : P.card ≤ n) : R.r P ≤ D.joint.simpleRank.r (D.pointsOn P) := by
  have span : D.joint.Spans ((D.pointsOn P).image Dot.repr) (P.image D.point) := by
    intro z hz
    by_cases loop : D.joint.Has ∅ z
    · exact loop.up (empty_subset _)
    have m := D.at_point (P := P) (c := z) ⟨loop,D.joint.member hz⟩
    exact (D.joint.dot_link loop).yx.up (singleton_subset_iff.mpr (mem_image_of_mem _ m))
  exact (D.supply.original_rank small).ge.trans span.bound

theorem hit (h : D.InFlat P c) (on : D.joint.Has {a.repr,b.repr} c) :
    D.joint.simpleRank.Has {a,b} (D.joint.dot c h.1) := by
  rw [simple_has,image_insert,image_singleton]
  exact ((D.joint.dot_link h.1).point _).mp on

theorem point_space (small : P.card ≤ r) (high : 4 ≤ R.r P) :
    PointSpace D.joint.simpleRank (D.pointsOn P) := by
  have le : r ≤ n := by have := D.window; omega
  have wide : 2 ≤ r := by have := R.cap P; omega
  refine ⟨fun a _ => D.joint.simple_live a,fun a _ b _ => D.joint.simple_unique a b,
    high.trans (D.points_rank (small.trans le)),?_,?_⟩
  · intro a ha b hb ne
    obtain ⟨c,hc,i⟩ := D.third_point small (mem_filter.mp ha).2 (mem_filter.mp hb).2
      (D.joint.simple_apart ne)
    exact ⟨_,D.at_point hc,D.joint.simple_interior i⟩
  intro a ha b hb d hd e he ab de cap
  simp only [simpleRank,pull,image_insert,image_singleton] at cap
  obtain ⟨x,hx,k,t⟩ := D.meet wide small (mem_filter.mp ha).2 (mem_filter.mp hb).2
    (mem_filter.mp hd).2 (mem_filter.mp he).2 (D.joint.simple_apart ab) (D.joint.simple_apart de) cap
  exact ⟨_,D.at_point hx,D.hit hx k,D.hit hx t⟩

end Rank.Scene
end QIso.Geometry

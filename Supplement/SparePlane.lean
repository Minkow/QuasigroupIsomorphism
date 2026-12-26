import Supplement.Perpendicular
import Supplement.PolarIndex.Plane
import Quasigroup.WittDifference

/-!
# A hyperbolic plane orthogonal to a prescribed subspace
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Submodule Sesqui Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  (O : Model K V)

def restriction (W : Submodule K V) (r : Regular O.B W) : Model K W where
  s := O.s
  B := {
    σ := O.B.σ
    ε := O.B.ε
    val x y := O.B x.val y.val
    add x y z := O.B.add x.val y.val z.val
    scale c x y := O.B.scale c x.val y.val
    swap x y := O.B.swap x.val y.val
    reg x h := Subtype.ext (r x.val x.property (fun y m => h ⟨y,m⟩)) }
  q x := O.q x.val
  marked := O.marked
  twist := O.twist
  sign := O.sign
  plain m := by
    obtain ⟨z,p⟩ := O.plain m
    exact ⟨funext fun x => congrFun z x.val,fun x => p x.val⟩
  extra m := by
    obtain ⟨s,p,q⟩ := O.extra m
    exact ⟨s,fun a x => p a x.val,fun x y => q x.val y.val⟩

theorem spare_of_radical [Finite V] [Finite K] (U : Submodule K V)
    (d : finrank K U + finrank K (perp O.B U ⊓ U : Submodule K V) + 3 ≤ finrank K V) :
    ∃ P : Pair O, P.u ∈ perp O.B U ∧ P.v ∈ perp O.B U := by
  obtain ⟨W,le,r,b⟩ := regular_part O.B U
  obtain ⟨t⟩ := PolarIndex.pair (restriction O W r) (by omega)
  exact ⟨⟨t.u.val,t.v.val,t.uu,t.vv,t.vu,t.qu,t.qv⟩,le t.u.property,le t.v.property⟩

theorem spare [Finite V] [Finite K] (U : Submodule K V) (d : 2 * finrank K U + 3 ≤ finrank K V) :
    ∃ P : Pair O, P.u ∈ perp O.B U ∧ P.v ∈ perp O.B U := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  apply spare_of_radical
  have r := Submodule.finrank_mono (show perp O.B U ⊓ U ≤ U from inf_le_right)
  omega

theorem size_line (K : Type v) [Field K] [Module K V] (x : V) :
    finrank K (K ∙ x) ≤ 1 := by
  by_cases h : x = 0
  · rw [Submodule.span_singleton_eq_bot.mpr h,finrank_bot]
    exact Nat.zero_le _
  exact (finrank_span_singleton h).le

theorem grow [Finite V] (U : Submodule K V) (x : V) :
    finrank K (U ⊔ K ∙ x : Submodule K V) ≤ finrank K U + 1 := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  exact (finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left (size_line K x) _)

theorem correct_norm (P : Pair O) (y : V) (u : O.B P.u y = 0) (v : O.B P.v y = 0) (x : V) :
    ∃ c : K, let w := y + (P.v + c • P.u)
             O.B w w = O.B x x ∧ O.q w = O.q x := by
  have ortho (c : K) : O.B y (P.v + c • P.u) = 0 := by
    rw [O.B.add,O.B.scale,O.B.flip_zero v,O.B.flip_zero u,mul_zero,add_zero]
  cases t : O.marked with
  | true =>
    refine ⟨O.q x - O.q y,?_⟩
    dsimp only
    obtain ⟨_,a,b⟩ := O.extra t
    rw [O.self t,O.self t,b,ortho,b,a,P.qv,P.qu,O.B.scale,P.vu]
    constructor <;> ring
  | false =>
    obtain ⟨q,h⟩ := O.plain t
    obtain ⟨a,ha⟩ := h x
    obtain ⟨b,hb⟩ := h y
    refine ⟨b-a,?_⟩
    dsimp only
    rw [O.B.add_left,O.B.add,ortho,O.B.add,O.B.flip_zero (ortho _),
      O.B.add_left,O.B.add,O.B.add ((b-a) • P.u),P.vv,O.B.scale,P.vu]
    rw [O.swap P.v ((b-a) • P.u),O.B.scale,P.vu,mul_one,O.B.scale,
      O.B.scale_left,P.uu,q]
    refine ⟨?_,rfl⟩
    rw [map_sub]
    linear_combination hb - ha

end QIso.Supplement.Isometry

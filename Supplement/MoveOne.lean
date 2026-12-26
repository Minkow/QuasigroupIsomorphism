import Supplement.SparePlane
import Supplement.ClassicalForms
import Quasigroup.RankOne
import Quasigroup.WittRestrict

/-!
# Vectors with prescribed pairings and rank-one transport

For a marked form the rank-one change preserves the value of the
quadratic form itself. Its denominator is the value of the form on
the displacement, including in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Submodule Sesqui Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  (O : Model K V)

theorem symmetric (m : O.marked = true) (x y : V) : O.B x y = O.B y x := by
  have h := congrArg O.q (add_comm x y)
  rw [(O.extra m).2.2,(O.extra m).2.2,add_comm (O.q x)] at h
  exact add_left_cancel h

theorem denominator_q {x y : V} (m : O.marked = true) (h : O.q y = O.q x) :
    O.q (x-y) = O.B (x-y) x := by
  rw [O.minus m,h,O.B.sub_left,O.self m,two_mul,symmetric O m y x]

theorem change_q {x y : V} (h : O.q y = O.q x) (d : O.B (x-y) x ≠ 0) (z : V) :
    O.q (O.B.change (x-y) (O.B (x-y) x) z) = O.q z := by
  cases m : O.marked with
  | false => rw [(O.plain m).1]; rfl
  | true =>
    let s := O.B (x-y) x
    let a := O.B (x-y) z / s
    have e : a * s = O.B (x-y) z := div_mul_cancel₀ _ d
    change O.q (z - a • (x-y)) = _
    rw [O.minus m,(O.extra m).2.1,O.B.scale,symmetric O m z (x-y),denominator_q O m h,
      mul_assoc,show a * O.B (x-y) x = O.B (x-y) z from e,add_sub_cancel_right]

variable [Finite V]

theorem move {x y : V} (b : O.B y y = O.B x x) (q : O.q y = O.q x)
    (ne : O.B y x ≠ O.B x x) :
    ∃ g ∈ fullGroup O, g x = y ∧
      (∀ z, O.B y z = O.B x z → g z = z) ∧
      ∀ z, g z - z ∈ (K ∙ (x-y) : Submodule K V) := by
  have d : O.B (x-y) x ≠ 0 := by rw [O.B.sub_left]; exact sub_ne_zero.mpr ne.symm
  have h := O.B.denominator b.symm d
  refine ⟨O.B.move _ _ h,⟨O.B.contained (O.B.move_mem h),change_q O q d⟩,?_,?_,?_⟩
  · change x - (O.B (x-y) x / O.B (x-y) x) • (x-y) = y
    rw [div_self d,one_smul,sub_sub_cancel]
  · intro z e
    change z - (O.B (x-y) z / O.B (x-y) x) • (x-y) = z
    rw [O.B.sub_left x y z,e,sub_self,zero_div,zero_smul,sub_zero]
  intro z
  let c := O.B (x-y) z / O.B (x-y) x
  change z - c • (x-y) - z ∈ _
  exact mem_span_singleton.mpr ⟨-c,by rw [neg_smul]; abel⟩

/-- Project the representative away from the spare plane. The plane is
chosen only against the constraints, before the representative is known. -/
theorem realize_with (U : Submodule K V)
    (pair : ∃ P : Pair O, P.u ∈ perp O.B U ∧ P.v ∈ perp O.B U) (x : V) (f : Dual K V) :
    ∃ y ∉ U, O.B y y = O.B x x ∧ O.q y = O.q x ∧ ∀ t ∈ U, O.B y t = f t := by
  obtain ⟨P,hu,hv⟩ := pair
  obtain ⟨w,rfl⟩ := represents O.B f
  let z := (P.project w).val
  have r := (P.part.orth _).mp (P.project w).property
  have a : O.B P.u z = 0 := by
    have e := r (1,0)
    change O.B ((1 : K) • P.u + (0 : K) • P.v) z = 0 at e
    rwa [one_smul,zero_smul,add_zero] at e
  have d : O.B P.v z = 0 := by
    have e := r (0,1)
    change O.B ((0 : K) • P.u + (1 : K) • P.v) z = 0 at e
    rwa [one_smul,zero_smul,zero_add] at e
  obtain ⟨c,b,q⟩ := correct_norm O P z a d x
  refine ⟨z + (P.v + c • P.u),?_,b,q,?_⟩
  · intro m
    have t := O.B.flip_zero (hu _ m)
    rw [O.B.add_left,O.B.flip_zero a,O.B.add_left,P.vu,O.B.scale_left,P.uu,
      mul_zero,add_zero,zero_add] at t
    exact one_ne_zero t
  intro t ht
  rw [O.B.add_left,O.B.add_left,hv t ht,O.B.scale_left,hu t ht,mul_zero,add_zero,add_zero]
  have e := P.recover w
  rw [P.part.apply] at e
  change (P.read w).1 • P.u + (P.read w).2 • P.v + z = w at e
  change O.B z t = O.B w t
  nth_rw 1 [←e]
  rw [O.B.add_left,O.B.add_left,O.B.scale_left,O.B.scale_left,hu t ht,hv t ht,
    mul_zero,mul_zero,add_zero,zero_add]

theorem realize_in [Finite K] (U : Submodule K V)
    (dim : 2 * finrank K U + 3 ≤ finrank K V) (x : V) (f : Dual K V) :
    ∃ y ∉ U, O.B y y = O.B x x ∧ O.q y = O.q x ∧ ∀ t ∈ U, O.B y t = f t := by
  exact realize_with O U (spare O U dim) x f

theorem realize [Finite K] (hi : 9 ≤ finrank K V) (U : Submodule K V)
    (dim : finrank K U ≤ 3) (x : V) (f : Dual K V) :
    ∃ y ∉ U, O.B y y = O.B x x ∧ O.q y = O.q x ∧ ∀ t ∈ U, O.B y t = f t :=
  realize_in O U (by omega) x f

end QIso.Supplement.Isometry

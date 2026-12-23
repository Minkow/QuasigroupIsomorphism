import Quasigroup.TrimNormal

/-! Scaling a reflexive form to a Hermitian form preserves its isometry group. The witness for the diagonal correction is scaled by the very same scalar. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Subgroup Parabolic Hyperbolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I] {s : Shape K}

open Module Clifford.Embedded
variable {X : Type u} [AddCommGroup X] [Module K X]
  {n : ℕ} {O : Polar.Model K X} (C : Polar.Chart O n)
set_option maxHeartbeats 520000

open Sesqui
variable {c : K} (hc : c ≠ 0) (hs : O.s.σ c = c * (-O.s.η))

def rescale (hc : c ≠ 0) (hs : O.s.σ c = c * (-O.s.η)) : Form K X where
  σ := O.s.σ
  ε := 1
  val x y := c * O.B x y
  add x y z := by rw [O.B.add,mul_add]
  scale a x y := by rw [O.B.scale,mul_left_comm]
  swap x y := by rw [O.B.swap,one_mul,map_mul,hs,O.twist,O.sign,mul_assoc]
  reg x h := O.B.reg x fun y => (mul_eq_zero.mp (h y)).resolve_left hc

def herm (hc : c ≠ 0) (hs : O.s.σ c = c * (-O.s.η)) (q : O.marked = false) :
    Polar.Model K X where
  s := hermitianShape O.s.σ O.s.invol
  B := rescale hc hs
  q := 0
  marked := false
  twist := rfl
  sign := (neg_neg _).symm
  plain _ := by
    refine ⟨rfl,?_⟩
    intro x
    obtain ⟨t,u⟩ := (O.plain q).2 x
    refine ⟨c*t,?_⟩
    change c * O.B x x + c*t - -1 * O.s.σ (c*t) = 0
    change O.B x x + t - O.s.η * O.s.σ t = 0 at u
    rw [map_mul,hs,neg_one_mul,mul_neg,neg_mul,neg_neg,mul_assoc,←mul_add,←mul_sub,u,mul_zero]
  extra t := by contradiction

include hc hs in
theorem invariant (q : O.marked = false) :
    isometries (herm hc hs q) = isometries O := by
  ext g
  constructor
  · intro a
    exact ⟨fun x y => mul_left_cancel₀ hc (a.1 x y),by rw [(O.plain q).1]; intro x; rfl⟩
  intro a
  exact ⟨fun x y => congrArg (c * ·) (a.1 x y),fun _ => rfl⟩

theorem normalize (O : Polar.Model K X) :
    ∃ U : Polar.Model K X, isometries U = isometries O ∧ Standard U.s := by
  by_cases h : ∀ x, O.s.σ x = x
  · exact ⟨O,rfl,untwisted h⟩
  have q : O.marked = false :=
    Bool.eq_false_iff.mpr (fun u => h (O.extra u).1.identity)
  obtain ⟨_,m,t⟩ := adjust (not_forall.mp h)
  exact ⟨herm m t q,invariant m t q,Or.inr (Or.inr ⟨not_forall.mp h,rfl⟩)⟩

end QIso.Trim


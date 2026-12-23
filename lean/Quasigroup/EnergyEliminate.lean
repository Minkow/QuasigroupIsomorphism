import Quasigroup.EnergySample

/-! Four equations on a resampled cell cancel every term except that cell, even for non-injective partial functions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Energy
open Finset Fourier
universe u v w t
variable {A : Type u} [AddCommGroup A] [Fintype A] {B : Type v} [AddCommGroup B]
  {I : Type w} [Fintype I] [DecidableEq I]
variable {K : Type t} [Field K] [Module K B]
  (f : A → B) (P : A → Prop)

def entry (W : Board I A) (i j : I × I) (x y : A) :=
  f (atCell (refill W i x y) j)

def relation (a : I × I → K) (W : Board I A) :=
  ∑ j, a j • f (atCell W j)

def holdsAt (a : I × I → K) (W : Board I A) :=
  a ≠ 0 ∧ full P W ∧ relation f a W = 0

omit [Fintype A] [Fintype I] [AddCommGroup B] in
theorem here (W : Board I A) (i : I × I) (x y : A) :
    entry f W i i x y = f (x+y) := by
  simp [entry,refill,atCell]

omit [Fintype A] [Fintype I] in
theorem away (W : Board I A) {i j : I × I} (e : j ≠ i) (x x' y y' : A) :
    entry f W i j x y + entry f W i j x' y' -
      (entry f W i j x' y + entry f W i j x y') = 0 := by
  by_cases h : j.1 = i.1
  · have w : j.2 ≠ i.2 := fun w => e (Prod.ext h w)
    simp only [entry,refill,atCell,Function.update_of_ne w]
    abel
  simp only [entry,refill,atCell,Function.update_of_ne h]
  abel

omit [Fintype A] in
theorem cancel (W : Board I A) (i : I × I) {a : I × I → K} (t : a i ≠ 0)
    {x x' y y' : A}
    (e₁ : relation f a (refill W i x y) = 0)
    (e₂ : relation f a (refill W i x' y') = 0)
    (e₃ : relation f a (refill W i x' y) = 0)
    (e₄ : relation f a (refill W i x y') = 0) :
    f (x+y) + f (x'+y') = f (x'+y) + f (x+y') := by
  have d := show relation f a (refill W i x y) + relation f a (refill W i x' y') -
      (relation f a (refill W i x' y) + relation f a (refill W i x y')) = 0 by
    simp only [e₁,e₂,e₃,e₄,add_zero,sub_self]
  simp only [relation,← sum_add_distrib,← sum_sub_distrib,← smul_add,← smul_sub] at d
  let v (j : I × I) := a j • (entry f W i j x y + entry f W i j x' y' -
    (entry f W i j x' y + entry f W i j x y'))
  change ∑ j, v j = 0 at d
  rw [Fintype.sum_eq_single (f := v) i
      (fun j e => smul_eq_zero.mpr (Or.inr (away f W e x x' y y')))] at d
  dsimp only [v] at d
  have r := (smul_eq_zero.mp d).resolve_left t
  change entry f W i i x y + entry f W i i x' y' -
      (entry f W i i x' y + entry f W i i x y') = 0 at r
  simp only [here,sub_eq_zero] at r
  exact r

end QIso.Energy


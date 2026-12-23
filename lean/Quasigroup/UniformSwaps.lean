import Quasigroup.UniformSteps

/-! Read signed swaps coordinate by coordinate. The positive leg
of each swap gives the triangle and transport equations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest.Uniform
open Corners Module
universe u v w d
variable {I : Type v} {B : Type w} [AddCommGroup B]
    {K : Type d} [Field K] [Module K B] {C : Type u} [Group C]
    [DistribMulAction C (Blocks (fun _ : I => B))] {i j k : I}
    {d : I → C} {A : End K B}

variable (R : Roots K (fun _ : I => B) C)

theorem switch (h : Acts d A) (i j : I) :
    d i*swapWord (step R) i j = swapWord (step R) i j*d j := by
  by_cases e : i = j
  · subst j; simp [step,swapWord]
  apply R.ext
  intro v
  rw [mul_smul,mul_smul]
  funext k
  by_cases a : k = i
  · subst k; rw [h.onBlock,at_first R e,at_first R e,h.onBlock]
  by_cases b : k = j
  · subst k; rw [h.away _ _ _ a,at_second R e,at_second R e,h.away _ _ _ e]
  rw [h.away _ _ _ a,other R e a b,other R e a b,h.away _ _ _ b]

theorem reverse (i j : I) :
    (swapWord (step R) i j)⁻¹ = swapWord (step R) j i := by
  by_cases e : i = j
  · subst j; simp [step,swapWord]
  apply inv_eq_of_mul_eq_one_right
  apply R.ext
  intro v
  rw [mul_smul,one_smul]
  funext k
  by_cases a : k = i
  · subst k; rw [at_first R e,at_first R (Ne.symm e)]
  by_cases b : k = j
  · subst k; rw [at_second R e,at_second R (Ne.symm e),neg_neg]
  rw [other R e a b,other R (Ne.symm e) b a]

theorem triangle (e : i ≠ j) (f : i ≠ k) (w : j ≠ k) :
    swapWord (step R) i j*swapWord (step R) j k =
      swapWord (step R) i k*swapWord (step R) i j := by
  apply R.ext
  intro v
  rw [mul_smul,mul_smul]
  funext t
  by_cases a : t = i
  · subst t; rw [at_first R e,at_first R w,at_first R f,other R e f.symm w.symm]
  by_cases b : t = j
  · subst t; rw [at_second R e,other R w e f,other R f (Ne.symm e) w,at_second R e]
  by_cases c : t = k
  · subst t; rw [other R e a b,at_second R w,at_second R f,at_first R e]
  rw [other R e a b,other R w b c,other R f a c,other R e a b]

theorem arrows (h : Acts d A) : Arrows d (step R) where
  axis i := by simp [step]
  member i j e := by rw [step_eq R e]; exact h.member R e 1
  chain _ _ _ := chain R
  sameTarget _ _ _ e f _ := target R e f
  sameSource _ _ _ e _ w := source R e w
  switch := switch R h
  reverse := reverse R
  triangle _ _ _ := triangle R

end QIso.BlockTest.Uniform

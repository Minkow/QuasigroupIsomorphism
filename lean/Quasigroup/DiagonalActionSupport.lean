import Quasigroup.DiagonalActionKernel

/-! Use one common arity for all blocks, with zero padding, and no factor equal to the field characteristic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}
open BlockTest BlockTest.Standard
attribute [local instance] naturalAction contra
attribute [local instance] onPoints
variable [Fintype I]

structure Space (f a : ℕ) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  fits : ⌊168*b⌋₊ ≤ a+1
  large : ∀ i, 200*(1+b) ≤ (A i).dim
  index : ∀ i, Real.logb (A i).p f ≤ b*(A i).dim

variable [Finite X] [MulAction (Changes A) X] {b : ℝ}
  (h : Space A (Nat.card X) a b) (x : X)
include h

omit [Fintype I] in
theorem one_support (i : I) : ∃ y : Sample (A i) ⌊168*b⌋₊,
    ∀ g : Special (A i), g • y = y → single A i g • x = x := by
  letI := MulAction.compHom X (single A i)
  exact SmallIndex.point_tuple (K := ZMod (A i).p) (N := Fin (A i).dim) (A i).p x h.nonneg
    (by rw [Fintype.card_fin]; exact h.large i)
    (by rw [Fintype.card_fin,Nat.card_eq_fintype_card,ZMod.card]; exact h.index i)

theorem support : ∃ y : Points A a,
    ∀ g : Changes A, determinant A g = 1 → g • y = y → g • x = x := by
  choose y u using one_support A h x
  let t : Points A a := fun j => part (A j.1.1) a (y j.1.1) j.1.2 j.2
  refine ⟨t,fun g hg ht => combine A (MulAction.stabilizer (Changes A) x) g hg ?_⟩
  intro i z e
  refine u i z (fixed (A i) h.fits _ z ?_)
  intro b k
  rw [e]
  exact congrFun ht ((i,b),k)

end QIso.DiagonalAction


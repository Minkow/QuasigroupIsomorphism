import Quasigroup.ScoreSieve

/-! An executable threshold test for squared correlations. All intermediate scores and comparisons are integer operations. -/
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
variable {X : Type u} [Fintype X] (g : X → ℤ) (q : X → ZMod n)

def raw : ℤ :=
  ∑ x, ∑ y, g x * g y * weight (q y - q x)

def passes (a b : ℕ) : Bool :=
  decide (((a : ℤ)*Fintype.card X)^2 ≤ (b:ℤ)^2 * raw g q)

def keep (S : Finset (X → ZMod n)) (a b : ℕ) :=
  S.filter fun f => passes g f a b

end QIso.Fourier.Score


import Supplement.LinearPair.Monomial

/-!
# A two-coordinate diagonal in the natural action

The elementary word for a balanced diagonal works over any field
and only needs two distinct coordinates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SL
open _root_.Matrix (SpecialLinearGroup)
open Subgroup BlockTest
universe v
variable {K T : Type v} [Field K] [Group T] {N : Type} [Fintype N] [DecidableEq N]
  {i j : N} {π : SpecialLinearGroup N K →* T}
open BlockTest.Standard
attribute [local instance] naturalAction
variable {g d s : SpecialLinearGroup N K} {σ : Equiv.Perm N} {c : N → Kˣ}
  {H : Subgroup (SpecialLinearGroup N K)}

open Steinberg

def diagonalPair (ij : i ≠ j) (x : Kˣ) : SpecialLinearGroup N K :=
  (_root_.QIso.BlockTest.contains_pair (H := ⊤) (fun _ _ _ _ => trivial) ij x.ne_zero).choose

theorem weights (ij : i ≠ j) (x : Kˣ) :
    Signed (diagonalPair ij x) (Equiv.refl N) (scalars i j x) := by
  have p : (diagonalPair ij x).val = _root_.Matrix.diagonal (BlockTest.balance i j (x : K)) :=
    (BlockTest.contains_pair (H := ⊤) (fun _ _ _ _ => trivial) ij x.ne_zero).choose_spec.2
  intro v k
  change _root_.Matrix.mulVec (diagonalPair ij x).val v k = _
  rw [p,_root_.Matrix.mulVec_diagonal]
  by_cases a : k = i
  · simp [BlockTest.balance,scalars,a]
  by_cases b : k = j
  · simp [BlockTest.balance,scalars,b,ij.symm]
  simp [BlockTest.balance,scalars,a,b]

end QIso.Supplement.SL

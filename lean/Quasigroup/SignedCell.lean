import Quasigroup.ParaPair
import Quasigroup.DetectionUse

/-! A coordinate, its opposite half and the matrix units on a split space. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

def opp : Side → Side
  | pos => neg
  | neg => pos

@[simp] theorem opp_opp (d : Side) : opp (opp d) = d := by cases d <;> rfl

@[simp] theorem opp_ne (d : Side) : opp d ≠ d := by cases d <;> decide

def row (d : Side) (i : I) : V I K →+ K := (coordinate i).comp (read d)

def atom (d : Side) (i : I) : K →+ V I K :=
  (place d).comp (AddMonoidHom.mk' (fun x : K => (Pi.single i x : I → K)) (by
    intro x y
    simp only [Pi.single_add]))

theorem row_self (d : Side) (i : I) (x : K) : row d i (atom d i x) = x := by
  cases d <;> change (Pi.single i x : I → K) i = x <;> simp

theorem row_away (d e : Side) (ne : i ≠ j) (x : K) : row d i (atom e j x) = 0 := by
  cases d <;> cases e
  · exact show (Pi.single j x : I → K) i = 0 by simp [ne]
  · rfl
  · rfl
  exact show (Pi.single j x : I → K) i = 0 by simp [ne]

theorem row_opp (d : Side) (i j : I) (x : K) : row (opp d) i (atom d j x) = 0 := by
  cases d <;> rfl

omit [DecidableEq I] in
theorem row_smul (d : Side) (i : I) (x : K) (v : V I K) :
    row d i (x • v) = x * row d i v := by cases d <;> rfl

theorem atom_smul (d : Side) (i : I) (x y : K) :
    x • atom d i y = atom d i (x*y) := by
  have h : x • (Pi.single i y : I → K) = Pi.single i (x*y) := by
    ext k
    rcases eq_or_ne k i with rfl|ne
    · simp
    simp [ne]
  cases d
  · exact Prod.ext h (smul_zero x)
  exact Prod.ext (smul_zero x) h

def unit (d : Side) (i : I) (e : Side) (j : I) : A I K := (atom d i).comp (row e j)

theorem unit_mul (d e f : Side) (i j k : I) :
    unit d i e j * unit e j f k = (unit d i f k : A I K) := by
  apply AddMonoidHom.ext
  intro x
  change atom d i (row e j (atom e j (row f k x))) = _
  rw [row_self]
  rfl

theorem unit_zero (d e f g : Side) (i k : I) {j l : I} (ne : j ≠ l) :
    unit d i e j * unit f l g k = (0 : A I K) := by
  apply AddMonoidHom.ext
  intro x
  change atom d i (row e j (atom f l (row g k x))) = _
  rw [row_away e f ne,map_zero]
  rfl


end QIso.Signed

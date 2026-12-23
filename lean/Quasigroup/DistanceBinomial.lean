import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Dvd

/-! The top finite difference is the sum over a full affine line. The proof also holds in characteristic two and for the zero direction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}
variable [Fact p.Prime]

theorem signed (v : k < p) :
    (-1 : ZMod p)^k * ((p-1).choose k : ZMod p) = 1 := by
  induction k with
  | zero => simp
  | succ i ih =>
    have a := (ZMod.natCast_eq_zero_iff _ _).mpr
      ((Fact.out : p.Prime).dvd_choose_self (Nat.succ_ne_zero i) v)
    have b : p.choose (i+1) = (p-1).choose i + (p-1).choose (i+1) :=
      (congrArg (fun n : ℕ => n.choose (i+1)) (show p = (p-1).succ by omega)).trans
        (Nat.choose_succ_succ _ _)
    rw [b,Nat.cast_add] at a
    rw [pow_succ, mul_assoc,neg_one_mul,← eq_neg_of_add_eq_zero_left a]
    exact ih (by omega)

def line (f : X → ZMod p) (h x : X) := ∑ k ∈ range p, f (x+k • h)

theorem line_eq (f : X → ZMod p) (h : X) :
    line f h = (fwdDiff h)^[p-1] f := by
  funext x
  have v := (Fact.out : p.Prime).pos
  rw [line,fwdDiff_iter_eq_sum_shift,show p-1+1=p by omega]
  refine sum_congr rfl fun k t => ?_
  have z := mem_range.mp t
  have a := signed (p := p) (k := p-1-k) (by omega)
  rw [Nat.choose_symm (show k ≤ p-1 by omega)] at a
  rw [zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    a,one_mul]

end QIso.Distance


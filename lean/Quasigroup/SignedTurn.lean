import Quasigroup.SignedAdapted

/-! A product of two opposite elementary moves satisfies the degree-two
identity on the marked rows in both half-spaces, over every field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

def turn (s : Shape K) (d : Side) (i j : I) : A I K :=
  step s d i j 1 * step s d j i (-1)

theorem on_half (s : Shape K) (d : Side) (i j k : I) (x y : K) :
    step s d i j x (atom d k y) =
      atom d k y + atom d i (x*row d j (atom d k y)) := by
  rw [step_apply,row_opp,mul_zero,map_zero,add_zero]

theorem on_column (s : Shape K) (d : Side) (ij : i ≠ j) (x : K) :
    turn s d i j (atom d i x) = -atom d j x := by
  rw [turn,prod_apply,on_half,row_self,neg_one_mul,map_add,on_half,on_half,
    row_away _ _ ij.symm,row_self,mul_zero,one_mul,map_zero,map_neg,map_neg]
  abel

theorem next_column (s : Shape K) (d : Side) (ij : i ≠ j) (x : K) :
    turn s d i j (atom d j x) = atom d j x + atom d i x := by
  rw [turn,prod_apply,on_half,row_away _ _ ij,mul_zero,map_zero,add_zero,
    on_half,row_self,one_mul]

theorem column_rel (s : Shape K) (d : Side) (ij : i ≠ j) (x : K) :
    turn s d i j (turn s d i j (atom d i x)) + atom d i x = turn s d i j (atom d i x) := by
  rw [on_column _ _ ij,map_neg,next_column _ _ ij]
  abel

theorem reversed (s : Shape K) (d : Side) (i j : I) :
    turn s d i j = step s (opp d) j i (-1) * step s (opp d) i j 1 := by
  have e := step_reverse s d i j 1
  have f := step_reverse s d j i (-1)
  rw [map_one] at e
  rw [map_neg,map_one,neg_neg] at f
  rw [turn,←e,←f]

end QIso.Signed

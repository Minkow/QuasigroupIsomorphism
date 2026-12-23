import Quasigroup.SignedTrace

/-! A spare index realizes the trace correction by a four-letter word
without assuming that diagonal root moves are present in the group. -/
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

variable {F : Component s I G} {C J B : Set I} {form : Bool}

variable {z v w : V I K}

omit [Fintype I] in
theorem far_half (d : Side) (i j : I) (x : K) : row d i (atom (opp d) j x) = 0 := by
  simpa only [opp_opp] using row_opp (opp d) i j x

theorem trace_word (s : Shape K) (d : Side) (ij : i ≠ j) (x : K) (z : V I K) :
    let r := step s d j i 1
    let u := pair s (opp d) i j x
    u (r z) = r (u z) + atom (opp d) i ((x+mate s (opp d) x) * row d i z) := by
  have second : row (opp d) j (pair s (opp d) i j x z) =
      row (opp d) j z + mate s (opp d) x * row d i z := by
    rw [pair_apply,opp_opp,map_add,map_add,row_self,row_away _ _ ij.symm,add_zero]
  have first : row d i (pair s (opp d) i j x z) = row d i z := by
    simpa only [opp_opp] using pair_opposite s (opp d) i j i x z
  dsimp only
  rw [pair_apply,opp_opp,step_hit,step_miss _ _ ij,step_apply s d j i 1 (pair _ _ _ _ _ _),
    first,second,step_apply,pair_apply,opp_opp]
  simp only [map_one,one_mul,neg_one_mul,add_mul,mul_add,map_add,map_neg]
  abel

theorem step_anchor (s : Shape K) (d : Side) (ij : i ≠ j) (x y : K) :
    step s d j i x (atom (opp d) i y) = atom (opp d) i y := by
  rw [step_apply,far_half,row_away _ _ ij.symm,mul_zero,mul_zero,map_zero,map_zero,add_zero,add_zero]

omit [Fintype I] in
theorem pivot_row (d : Side) (i : I) (x : K) : row d i (pivot d i x) = 1 := by
  rw [pivot,map_add,row_self,far_half,add_zero]

omit [Fintype I] in
theorem pivot_other (d : Side) (i : I) (x : K) : row (opp d) i (pivot d i x) = x := by
  rw [pivot,map_add,row_opp,row_self,zero_add]


end QIso.Signed

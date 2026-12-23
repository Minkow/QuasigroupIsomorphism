import Quasigroup.SignedRootFlag

/-! Two additive identities behind the group relation. The quadratic
term vanishes because the remote parameter has one signed entry. -/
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

theorem diff_same (s : Shape K) (d e : Side) {i : I} (jk : j ≠ k)
    (x y : K) : diff s d i e k x (atom d j y) = 0 := by
  rw [diff_apply,remote _ _ _ jk.symm,row_opp,mul_zero,map_zero,map_zero,zero_add]

theorem diff_own (s : Shape K) (d e : Side) (ik : i ≠ k) (x y : K) :
    diff s d i e k x (atom e k y) = 0 := by
  rw [diff_apply,signal_atom,row_opp,row_away _ _ ik,mul_zero,mul_zero,map_zero,map_zero,zero_add]

theorem no_second (s : Shape K) (d e : Side) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (x : K) (v : V I K) :
    diff s d i e k x (turn s d i j (turn s d i j (diff s d i e k x v))) = 0 := by
  rw [diff_apply s d i e k x v,map_add,on_column _ _ ij,still_turn _ _ _ ik jk,
    map_add,map_neg,next_column _ _ ij,still_turn _ _ _ ik jk,
    map_add,map_neg,map_add,diff_same _ _ _ jk,diff_same _ _ _ ik,diff_own _ _ _ ik,
    zero_add,neg_zero,zero_add]

theorem first_order (s : Shape K) (d e : Side) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (x : K) (v : V I K) :
    diff s d i e k x (turn s d i j (turn s d i j v)) +
      turn s d i j (turn s d i j (diff s d i e k x v)) =
      turn s d i j (diff s d i e k x (turn s d i j v)) := by
  simp only [diff_apply,signal_turn s d e ik jk,map_add,still_turn s d e ik jk]
  have m := column_rel s d ij (signal s (atom e k x) v)
  have n := congrArg (fun a => atom e k (x * sign s d * a)) (row_rel s d ij v)
  dsimp only at n
  rw [mul_add,map_add] at n
  conv_rhs => rw [←m,←n]
  abel


end QIso.Signed

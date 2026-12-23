import Quasigroup.SignedTurnRows
import Quasigroup.SignedRoot

/-! A move between the first marked row and a remote row strictly
lowers the flag. Only the marked half determines the flag. -/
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

theorem root_lowers (ik : i ≠ k) (jk : j ≠ k)
    (act : acts (V I K) g = push s d i (atom e k x)) :
    Lowers (plane K d i j) (wall K d i j) g := by
  have step (v : V I K) : g • v - v =
      atom d i (signal s (atom e k x) v) + atom e k (x * sign s d * row (opp d) i v) := by
    change acts (V I K) g v - v = _
    rw [act]
    exact diff_apply _ _ _ _ _ _ _
  constructor
  · intro v
    rw [step]
    exact (wall K d i j).add_mem (in_wall ..) (in_far d e ik jk _)
  · intro v m
    rw [step,show row (opp d) i v = 0 from m.1,mul_zero,map_zero,add_zero]
    exact in_first ..
  rintro _ ⟨a,b,rfl⟩
  apply sub_eq_zero.mp
  rw [step,map_add,remote _ _ _ ik.symm,remote _ _ _ jk.symm,zero_add,map_add,
    row_opp,row_opp,zero_add,mul_zero,map_zero,map_zero,zero_add]

theorem still_step (s : Shape K) (d e : Side) (ik : i ≠ k) (jk : j ≠ k) (x y : K) :
    step s d i j x (atom e k y) = atom e k y := by
  rw [step_apply,row_away _ _ jk,row_away _ _ ik,mul_zero,mul_zero,map_zero,map_zero,add_zero,add_zero]

theorem still_turn (s : Shape K) (d e : Side) (ik : i ≠ k) (jk : j ≠ k) (x : K) :
    turn s d i j (atom e k x) = atom e k x := by
  rw [turn,prod_apply,still_step _ _ _ jk ik,still_step _ _ _ ik jk]

theorem row_step (s : Shape K) (d e : Side) (ik : i ≠ k) (jk : j ≠ k)
    (x : K) (z : V I K) : row e k (step s d i j x z) = row e k z := by
  rw [step_apply,map_add,map_add,row_away _ _ ik.symm,row_away _ _ jk.symm,add_zero,add_zero]

theorem signal_turn (s : Shape K) (d e : Side) (ik : i ≠ k) (jk : j ≠ k)
    (x : K) (z : V I K) : signal s (atom e k x) (turn s d i j z) = signal s (atom e k x) z := by
  rw [signal_atom,turn,prod_apply,row_step _ _ _ ik jk,row_step _ _ _ jk ik,signal_atom]


end QIso.Signed

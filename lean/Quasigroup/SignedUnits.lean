import Quasigroup.SignedLevi

/-! Two consecutive Levi differences isolate one signed matrix unit.
Windows on disjoint indices instead have product zero. -/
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

def jump (s : Shape K) (d : Side) (i j : I) (x : K) := step s d i j x - 1

theorem jump_apply (s : Shape K) (d : Side) (i j : I) (x : K) (v : V I K) :
    jump s d i j x v = atom d i (x * row d j v) +
      atom (opp d) j (-s.σ x * row (opp d) i v) := by
  change step s d i j x v - v = _
  rw [step_apply]
  abel

theorem jump_skip (s : Shape K) (d e : Side) (ij : i ≠ j) (kj : k ≠ j)
    (x y : K) : jump s d i k x (atom e j y) = 0 := by
  rw [jump_apply,row_away _ _ kj,row_away _ _ ij,mul_zero,mul_zero,map_zero,map_zero,zero_add]

theorem jump_zero (s : Shape K) (d e : Side) (ia : i ≠ a) (ib : i ≠ b)
    (ja : j ≠ a) (jb : j ≠ b) (x y : K) :
    jump s d i j x * jump s e a b y = 0 := by
  apply AddMonoidHom.ext
  intro v
  rw [prod_apply,jump_apply s e,map_add,jump_skip _ _ _ ia ja,jump_skip _ _ _ ib jb,zero_add]
  rfl

theorem consecutive (s : Shape K) (d : Side) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    jump s d i j 1 * jump s d j k 1 = unit d i d k := by
  apply AddMonoidHom.ext
  intro v
  rw [prod_apply,jump_apply s d j,map_add,jump_skip _ _ _ ik jk,add_zero,jump_apply,
    row_self,row_away _ _ ij,mul_zero,map_zero,add_zero,one_mul,one_mul]
  rfl


end QIso.Signed

import Quasigroup.SignedReadings

/-! Every signed elementary difference, including an upper or lower
form root, splits into two rank-one readings. Either order is allowed. -/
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

def bit (s : Shape K) (d : Side) (i : I) (e : Side) (j : I) (x : K) : A I K :=
  (atom d i).comp (signal s (atom e j x))

theorem bit_apply (s : Shape K) (d : Side) (i : I) (e : Side) (j : I)
    (x : K) (v : V I K) :
    bit s d i e j x v = atom d i (signal s (atom e j x) v) := rfl

def diff (s : Shape K) (d : Side) (i : I) (e : Side) (j : I) (x : K) :=
  push s d i (atom e j x) - 1

theorem diff_apply (s : Shape K) (d : Side) (i : I) (e : Side) (j : I)
    (x : K) (v : V I K) :
    diff s d i e j x v =
      atom d i (signal s (atom e j x) v) + atom e j (x * sign s d * row (opp d) i v) := by
  change push s d i (atom e j x) v - v = _
  rw [push_atom,signal_atom]
  abel

theorem diff_split (s : Shape K) (d : Side) (i : I) (e : Side) (j : I) (x : K) :
    diff s d i e j x = bit s d i e j x + bit s e j d i (weight s d (x * sign s d)) := by
  apply AddMonoidHom.ext
  intro v
  change diff s d i e j x v = bit s d i e j x v + bit s e j d i _ v
  rw [diff_apply,bit_apply,bit_apply,signal_atom s d,weight_invol]

theorem diff_miss (s : Shape K) (d e f : Side) (ia : i ≠ a) (ja : j ≠ a) (x y : K) :
    diff s d i e j x (atom f a y) = 0 := by
  rw [diff_apply,remote _ _ _ ja,row_away _ _ ia,mul_zero,map_zero,map_zero,zero_add]

theorem disjoint (s : Shape K) (d e f h : Side)
    (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b) (x y : K) :
    diff s d i e j x * diff s f a h b y = 0 := by
  apply AddMonoidHom.ext
  intro z
  rw [prod_apply,diff_apply s f,map_add,diff_miss _ _ _ _ ia ja,diff_miss _ _ _ _ ib jb,zero_add]
  rfl


end QIso.Signed

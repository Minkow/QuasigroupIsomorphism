import Quasigroup.SignedSignal

/-! A signed elementary motion moves the parameter vector into a
reference row and updates one opposite input in the complementary direction. -/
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

def sign (s : Shape K) : Side → K
  | pos => 1
  | neg => -s.σ s.η

def twin (s : Shape K) (d : Side) (i : I) : V I K →+ K :=
  AddMonoidHom.mk' (fun z => sign s d * row (opp d) i z)
    (by intro x y; simp only [map_add,mul_add])

def push (s : Shape K) (d : Side) (i : I) (a : V I K) : A I K :=
  AddMonoidHom.mk' (fun z => z + atom d i (signal s a z) + twin s d i z • a)
    (by intro x y; simp only [map_add,add_smul]; abel)

theorem push_apply (s : Shape K) (d : Side) (i : I) (a z : V I K) :
    push s d i a z = z + atom d i (signal s a z) + twin s d i z • a := rfl

theorem push_atom (s : Shape K) (d e : Side) (i k : I) (x : K) (z : V I K) :
    push s d i (atom e k x) z =
      z + atom d i (weight s e x * row (opp e) k z)
        + atom e k (x * sign s d * row (opp d) i z) := by
  rw [push_apply,signal_atom,atom_smul]
  change _ + atom e k (sign s d * row (opp d) i z * x) = _
  rw [mul_comm _ x,←mul_assoc]

theorem target (s : Shape K) (d : Side) (i : I) {a : V I K} (ha : row d i a = 0)
    (z : V I K) : row d i (push s d i a z) = row d i z + signal s a z := by
  rw [push_apply,map_add,map_add,row_self,row_smul,ha,mul_zero,add_zero]

theorem untouched (s : Shape K) (d e : Side) (ne : j ≠ i) {a : V I K}
    (ha : row e j a = 0) (z : V I K) : row e j (push s d i a z) = row e j z := by
  rw [push_apply,map_add,map_add,row_away _ _ ne,row_smul,ha,mul_zero,add_zero,add_zero]

theorem twice (s : Shape K) (d : Side) (i : I) (a b : V I K)
    (ne : ∀ x : K, signal s a (atom d i x) = 0) (z : V I K) :
    signal s a (push s d i b z) = signal s a z + signal s a b * twin s d i z := by
  rw [push_apply,map_add,map_add,ne,add_zero,signal_scale,mul_comm]


end QIso.Signed

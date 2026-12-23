import Quasigroup.PhaseScanLaws

/-! Executable permutations of computed row identifiers. The proof parameter supplies no run-time operations. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

variable [DecidableEq X] [Fintype X]

open FlagScan
variable {B : Deck X}

namespace Law
variable (c : Law n B S)

def apply (g : G) (a : Index n B S) : Index n B S :=
  ⟨_,c.valid a g⟩

theorem unit (a : Index n B S) : c.apply 1 a = a := Subtype.ext (c.one a)

theorem mul (g h : G) (a : Index n B S) :
    c.apply (g*h) a = c.apply g (c.apply h a) := Subtype.ext (c.product g h a)

def perm : G →* Equiv.Perm (Index n B S) where
  toFun g := {
    toFun := c.apply g
    invFun := c.apply g⁻¹
    left_inv a := by rw [←c.mul,inv_mul_cancel,c.unit]
    right_inv a := by rw [←c.mul,mul_inv_cancel,c.unit] }
  map_one' := Equiv.ext c.unit
  map_mul' g h := Equiv.ext (c.mul g h)

end Law

def offset (g : G) (a : Index n B S) : ZMod n := (transport B S g a.val).2

theorem comp (c : Law n B S) (g h : G) (a : Index n B S) :
    offset (g*h) a = offset h a + offset g (c.perm h a) :=
  c.change g h a

end QIso.PhaseScan


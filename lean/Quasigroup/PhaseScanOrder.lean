import Quasigroup.PhaseScanRun

/-! A deterministic enumeration of each computed set by the lexicographic order of the least nonnegative residues. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

variable [DecidableEq X] [Fintype X]

def residueOrder (n : ℕ) [NeZero n] : LinearOrder (ZMod n) :=
  LinearOrder.lift' ZMod.val (ZMod.val_injective n)
attribute [local instance] residueOrder

def ordered (n : ℕ) [NeZero n] (x : X) (S : List G) :=
  (scan n x S).sort (· ≤ ·)

theorem ordered_mem : L ∈ ordered n x S ↔ L ∈ scan n x S := Finset.mem_sort _

theorem once : (ordered n x S).Nodup := Finset.sort_nodup _ _

theorem ordered_size : (ordered n x S).length = (scan n x S).card := Finset.length_sort _

end QIso.PhaseScan


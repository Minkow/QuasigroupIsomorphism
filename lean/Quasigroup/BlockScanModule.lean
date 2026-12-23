import Quasigroup.BlockScanProjection

/-! A block type with computable membership and arithmetic. Its carrier is the actual finite set read from the input. -/
set_option autoImplicit false
namespace QIso.BlockScan
open Module Submodule
universe u v w
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V]
    {x y : V} {A B O : Finset V}
set_option maxHeartbeats 430000

variable {G : Type u} [Group G] [DistribMulAction G V]
    {L : List V} {C : Finset V}

open Short CyclicScan
variable [Fintype V]

def space (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (i : Label L) :
    Submodule (ZMod p) V where
  carrier := hull i.val
  zero_mem' := zero_hull _
  add_mem' := by
    intro x y a b
    exact (addHull i.val).add_mem a b
  smul_mem' := by
    intro c x a
    exact (hull_iff p).mpr ((block p i).smul_mem c ((hull_iff p).mp a))

theorem space_eq (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (i : Label L) :
    space p i = block p i := Submodule.ext (fun _ => hull_iff p)

instance pointsFinite (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (i : Label L) :
    Fintype (space p i) :=
  inferInstanceAs (Fintype ↥(hull i.val))

end QIso.BlockScan


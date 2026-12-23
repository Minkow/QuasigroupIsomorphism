import Quasigroup.PhaseScanBases

/-! Find a first overlap of translates of the old orbit. Store one witness point per successful power, in the order of the orbit traversal. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

variable [DecidableEq X] [Fintype X]

variable (g : G) (S : List G) (x : X)

def points := (Position.reps S x).map fun u => u • x

theorem point_mem (y : X) : y ∈ points S x ↔ y ∈ orbit S x :=
  List.mem_toFinset.symm.trans mem

def records :=
  let O := points S x
  (List.range (Fintype.card X)).filterMap fun i =>
    (O.find? (fun y => decide (g^(i+1) • y ∈ O))).map (Prod.mk (i+1))

def overlap : ℕ × X := ((records g S x).argmin Prod.fst).getD (0,x)

def Hit (k : ℕ) (y : X) := y ∈ orbit S x ∧ g^k • y ∈ orbit S x

theorem record {u : ℕ × X} (h : u ∈ records g S x) :
    0 < u.1 ∧ u.1 ≤ Fintype.card X ∧ Hit g S x u.1 u.2 := by
  obtain ⟨i,hi,t⟩ := List.mem_filterMap.mp h
  obtain ⟨y,m,rfl⟩ := Option.map_eq_some_iff.mp t
  have r := List.find?_some m
  exact ⟨Nat.succ_pos _,List.mem_range.mp hi,(point_mem S x _).mp (List.mem_of_find?_eq_some m),
    (point_mem S x _).mp (of_decide_eq_true r)⟩

theorem recorded {k : ℕ} {y : X} (p : 0 < k) (b : k ≤ Fintype.card X) (h : Hit g S x k y) :
    ∃ z, (k,z) ∈ records g S x := by
  cases k with
  | zero => omega
  | succ i =>
    have u : ((points S x).find? (fun z => decide (g^(i+1) • z ∈ points S x))).isSome :=
      List.find?_isSome.mpr ⟨y,(point_mem S x y).mpr h.1,decide_eq_true ((point_mem S x _).mpr h.2)⟩
    obtain ⟨z,e⟩ := Option.isSome_iff_exists.mp u
    exact ⟨z,List.mem_filterMap.mpr ⟨i,List.mem_range.mpr b,Option.map_eq_some_iff.mpr ⟨z,e,rfl⟩⟩⟩

end QIso.PhaseScan


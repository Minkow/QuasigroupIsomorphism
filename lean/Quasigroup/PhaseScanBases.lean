import Quasigroup.PhaseScanCriterion
import Quasigroup.FlagScanDeck

/-! Choose the first point of each orbit in the supplied enumeration. The orbit traversal is shared by all membership tests for this point. -/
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

def members (S : List G) (x : X) : Finset X :=
  ((Position.reps S x).map fun g => g • x).toFinset

theorem mem {y : X} : y ∈ members S x ↔ y ∈ orbit S x := by
  rw [members,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨g,hg,rfl⟩
    have h := (Schreier.closed (Position.fixes_ok x (G := G)) (Position.small S x)).1
    exact ⟨⟨g,h.inside g hg⟩,rfl⟩
  rintro ⟨g,rfl⟩
  obtain ⟨t,ht⟩ := Position.covers S (y := x) g.property
  exact ⟨t,List.mem_of_find?_eq_some ht,(Position.found S ht).2⟩

def find (B : Deck X) (S : List G) (x : X) : Option X :=
  let F := members S x
  B.entries.find? fun y => decide (y ∈ F)

def base (B : Deck X) (S : List G) (x : X) : X := (find B S x).getD x

theorem first (B : Deck X) (S : List G) (x : X) : find B S x = some (base B S x) := by
  have u : (find B S x).isSome :=
    List.find?_isSome.mpr ⟨x,B.all x,decide_eq_true (mem.mpr (start S x))⟩
  obtain ⟨y,h⟩ := Option.isSome_iff_exists.mp u
  rw [base,h]
  rfl

theorem belongs (B : Deck X) (S : List G) (x : X) : base B S x ∈ orbit S x :=
  by
    have e := first B S x
    unfold find at e
    have u := List.find?_some e
    exact mem.mp (of_decide_eq_true u)

theorem same {y : X} (m : y ∈ orbit S x) : base B S y = base B S x := by
  have eq : members S y = members S x := by
    ext z
    rw [mem,mem,show orbit S y = orbit S x from MulAction.orbit_eq_iff.mpr m]
  have e : find B S y = find B S x := by rw [find,find,eq]
  rw [first,first] at e
  exact Option.some.inj e

end QIso.PhaseScan


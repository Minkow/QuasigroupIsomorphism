import Quasigroup.SparseRotationGather
import Quasigroup.SparseRotationSelect
import Quasigroup.PhaseScanMatrix

/-! The row data are computed from one orbit traversal and one pass over its points. No choice of an element of the translation group is required. -/
set_option autoImplicit false
namespace QIso.SparseRotation
open Shifts PhaseScan FlagScan
attribute [local instance] PhaseScan.residueOrder
universe u v w t r
variable {n : ℕ} [NeZero n] {G : Type u} [Group G] {X : Type v} [MulAction G X]
    [DecidableEq X] [Fintype X] {Z : Type t} [LinearOrder Z] {S : List G} {B : Deck X}
set_option maxHeartbeats 720000

def events (S : List G) (a : Key X n) (f : X → Z) : Bag (ZMod n) Z :=
  let w := values a.1 S a.2
  gather (members S a.1) w f

omit [NeZero n] [LinearOrder Z] in
theorem event_size (a : Key X n) (f : X → Z) : (events S a f).card ≤ Fintype.card X :=
  (size _ _ _).le.trans (Finset.card_le_univ _)

omit [LinearOrder Z] in
theorem present (a : Key X n) (f : X → Z) : Present (events S a f) := by
  refine ⟨values a.1 S a.2 a.1,occupied.mpr ⟨f a.1,?_⟩⟩
  exact Multiset.mem_map.mpr ⟨a.1,Finset.mem_val.mpr (mem.mpr (start S _)),rfl⟩

theorem trials (a : Key X n) (f : X → Z) :
    (options (events S a f)).card ≤ Fintype.card X :=
  (options_bound _).trans (event_size _ _)

def report (S : List G) (a : Key X n) (f : X → Z) :=
  code (events S a f)

def paint (n : ℕ) [NeZero n] (B : Deck X) (S : List G) (f : X → Z) :
    Pattern (Index n B S) (ZMod n) (Label (ZMod n) Z) :=
  ⟨fun i => (report S i.val f).1,fun i => (report S i.val f).2⟩

end QIso.SparseRotation


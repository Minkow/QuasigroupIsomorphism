import Quasigroup.FormScanTrial
import Quasigroup.FormScanMemo
import Quasigroup.KeySpaceIndex

/-! Share a coordinate table across all row candidates and materialize each seed before propagation. The proof compares the entire search result, not only success or failure. -/
set_option autoImplicit false
namespace QIso.FormScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField KeySpace
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000

@[noinline] def indexed (U : Index D) (a : Tuple D) : Bank D.V :=
  letI := D.table.dec
  let f := D.table.cache (Y := fun _ => D.V) (functional D U a)
  let seed := store D.table (fun z => if z = D.unit then f.get else 0)
  let result := steps S D.table D.table.entries.length {0,D.unit} seed
  store D.table (read result)

theorem indexed_eq : indexed S D (KeySpace.index D) = trial S D := by
  funext a
  simp only [indexed,Deck.cache_eq,functional_eq,trial,steps_read,read_store,propagate]

def fast : Option (Bank D.V) :=
  let U := KeySpace.index D
  let attempt := fun a => check S D (read (indexed S D U a))
  ((tuples D).find? attempt).map (indexed S D U)

theorem fast_eq : fast S D = search S D := by
  simp only [fast,indexed_eq,search]

end QIso.FormScan


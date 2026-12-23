import Quasigroup.FormScanCheck

/-! Search one scalar row per dual tuple and store the accepted table. The code never enumerates candidate matrices. -/
set_option autoImplicit false
namespace QIso.FormScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField KeySpace
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000

@[noinline] def trial (a : Tuple D) : Bank D.V :=
  letI := D.table.dec
  let U := row D a
  store D.table (propagate S D.table D.unit U)

def search : Option (Bank D.V) :=
  let attempt := fun a => check S D (read (trial S D a))
  ((tuples D).find? attempt).map (trial S D)

theorem returns {C : Bank D.V} (h : search S D = some C) :
    Valid S D (read C) := by
  obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp h
  have t := List.find?_some e
  exact (check_iff S D _).mp t

theorem succeeds {a : Tuple D} (m : a ∈ tuples D) (h : Valid S D (read (trial S D a))) :
    ∃ C, search S D = some C := by
  unfold search
  dsimp only
  refine Option.isSome_iff_exists.mp ?_
  rw [Option.isSome_map,List.find?_isSome]
  exact ⟨a,m,(check_iff S D _).mpr h⟩

theorem trial_eq (gen : groupOf S = ⊤) (span : Spans G D.unit)
    (B : Table D.V) (h : Valid S D B) (a : Tuple D) (e : row D a = B D.unit) :
    read (trial S D a) = B := by
  letI := D.table.dec
  rw [trial,read_store,e]
  refine propagate_eq S (h.fixed gen) ?_ gen D.table _ span
  intro x y z
  exact eq_sub_of_add_eq ((h.2.2.2.1 (x-y) y z).symm.trans (by rw [sub_add_cancel]))

end QIso.FormScan


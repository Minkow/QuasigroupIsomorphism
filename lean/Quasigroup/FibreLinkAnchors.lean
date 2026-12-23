import Quasigroup.FibreLinkWitness
import Quasigroup.FibreLinkLists

/-! Reject if a source or target has no incident arrow in the requested coset. Otherwise obtain all anchors from the entry answers for that same coset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
namespace Matrix
variable [Finite I] [Finite J] {R : Matrix G I J} (T : I → J → State G)
def ready : Bool :=
  (BatchSlice.list I).all (fun i => (seek (T i) (BatchSlice.list J)).isSome) &&
    (BatchSlice.list J).all (fun j => (seek (fun i => T i j) (BatchSlice.list I)).isSome)

omit [Group G] in
theorem ready_iff : ready T = true ↔
    (∀ i, (seek (T i) (BatchSlice.list J)).isSome) ∧
    (∀ j, (seek (fun i => T i j) (BatchSlice.list I)).isSome) := by
  simp only [ready,Bool.and_eq_true,List.all_eq_true,BatchSlice.present,true_implies]

variable {P : G → Prop} (valid : ∀ i j, (reply (T i j)).Correct (fun g => P g ∧ R.edge i j g))

include valid in
theorem necessary {g : G} (p : P g) (e : R.covers g) : ready T = true := by
  refine (ready_iff T).mpr ⟨fun i => ?_,fun j => ?_⟩
  · obtain ⟨j,h⟩ := e.1 i
    exact List.find?_isSome.mpr ⟨j,BatchSlice.present _,found (valid i j) ⟨p,h⟩⟩
  obtain ⟨i,h⟩ := e.2 j
  exact List.find?_isSome.mpr ⟨i,BatchSlice.present _,found (valid i j) ⟨p,h⟩⟩

def extract (h : ready T = true) : R.Anchors := by
  let v := (ready_iff T).mp h
  let l (i : I) := pick (T i) (BatchSlice.list J) (v.1 i)
  let r (j : J) := pick (fun i => T i j) (BatchSlice.list I) (v.2 j)
  exact ⟨fun i => (l i).val.1,fun i => (l i).val.2,
    fun i => (yes (valid i (l i).val.1) (l i).property).2,
    fun j => (r j).val.1,fun j => (r j).val.2,
    fun j => (yes (valid (r j).val.1 j) (r j).property).2⟩

end Matrix
end QIso.FibreLink


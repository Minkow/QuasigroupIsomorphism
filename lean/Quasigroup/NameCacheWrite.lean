import Quasigroup.NameCacheGraph

/-! Write the image of each source name once. After the table has been formed, inverse lookup needs no second evaluation of the old bijection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameCache
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts
universe u v w t
variable {G : Type u} [Group G] {I J X Y : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 310000

variable [Fintype I]

def write (e : I ≃ J) : Graph I J where
  rows := (Finset.univ : Finset I).toList.map (fun i => (i,e i))
  valid := ⟨e,by intro i j; simp⟩

theorem size (e : I ≃ J) : (write e).rows.length = Nat.card I := by
  simp [write,Nat.card_eq_fintype_card]

theorem entry (e : I ≃ J) (i : I) (j : J) :
    (i,j) ∈ (write e).rows ↔ e i = j := by
  simp [write]

@[noinline] def freeze (e : I ≃ J) : I ≃ J := (write e).view

theorem freeze_eq (e : I ≃ J) : freeze e = e :=
  Equiv.ext (fun i => ((entry e _ _).mp ((write e).row i)).symm)

theorem once (e : I ≃ J) :
    (write e).rows.map Prod.fst = (Finset.univ : Finset I).toList := by
  simp [write,List.map_map,Function.comp_def]

theorem unique (e : I ≃ J) : ((write e).rows.map Prod.snd).Nodup := by
  rw [write,List.map_map]
  exact (Finset.nodup_toList _).map e.injective
end QIso.NameCache


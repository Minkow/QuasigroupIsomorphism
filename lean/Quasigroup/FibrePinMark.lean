import Quasigroup.FibrePinMove
import Quasigroup.FibrePinRead

/-! The set of all detecting points is the position to transport. Equal coordinate kernels deliberately give equal positions, even for several trivial groups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePin
open Glue Glue.Active FibreAction FibreLink Equiv Short Schreier Finset
universe u
variable {I G H : Type u} [Group G] [Group H] {K : I → Type u} [∀ i, Group (K i)]
    {π : H →* G} (D : Extension K π) (B : Board H)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 350000
variable [Fintype I] [∀ i, Finite (K i)] (i : I)
variable (d : Detects D B) (m : D.Respects)

def region : Finset B.X :=
  letI := B.labels.dec
  (B.labels.entries.filter (check D B i)).toFinset

theorem region_iff (x : B.X) : x ∈ region D B i ↔ Reads D B i x := by
  letI := B.labels.dec
  rw [region,List.mem_toFinset,List.mem_filter,and_iff_right (B.labels.all x),checked]

def seek := B.labels.entries.find? (check D B i)

include d in
theorem present : (seek D B i).isSome := by
  obtain ⟨x,h⟩ := d i
  exact List.find?_isSome.mpr ⟨x,B.labels.all x,(checked D B i x).mpr h⟩

def mark := (seek D B i).get (present D B i d)

theorem marked : Reads D B i (mark D B i d) := by
  have e : seek D B i = some (mark D B i d) := (Option.some_get (present D B i d)).symm
  unfold seek at e
  exact (checked D B i _).mp (List.find?_some e)

include d in
theorem sent (g : H) (j : I) :
    (B.act g).finsetCongr (region D B i) = region D B j ↔ Route D g i j := by
  constructor
  · intro e
    apply route (marked D B i d)
    rw [←region_iff,←e]
    exact Finset.mem_map_of_mem _ ((region_iff D B _ _).mpr (marked D B i d))
  intro r
  apply Finset.ext
  intro y
  change y ∈ (region D B i).map (B.act g).toEmbedding ↔ _
  rw [Finset.mem_map,region_iff]
  constructor
  · rintro ⟨x,p,rfl⟩
    exact move ((region_iff D B i x).mp p) r
  intro h
  exact ⟨_,(region_iff D B i _).mpr (move h r.inv),by rw [map_inv]; exact Perm.apply_inv_self (B.act g) y⟩

end QIso.FibrePin


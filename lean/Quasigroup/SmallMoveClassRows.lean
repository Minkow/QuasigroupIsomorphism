import Quasigroup.SmallMovePartition
import Quasigroup.SmallMovePick

/-! Score one compressed generating list for each class. The normal closure of the single witness is present even if the representative chosen by the search is a different element. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {S T W : List G} {b r k : ℕ}
    {member : G → List G → Bool} (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

variable [DecidableEq G]

open Moving

def classRows (member : G → List G → Bool) (S W : List G) :=
  (classes S W.length W).map (select member)

variable [Finite G] (gen : groupOf S = ⊤) (closed : stable W)
include ok gen closed

theorem one_row (m : T ∈ classRows member S W) :
    (groupOf T).Normal ∧ (∀ x ∈ T, x ∈ W) ∧ 2^T.length ≤ Nat.card G := by
  obtain ⟨U,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,h,rfl⟩ := select_class gen closed k
  refine ⟨?_,fun y t => class_sub gen closed h ((Short.contained member _).subset t),
    (Short.short ok _).trans (NormalList.in_G _)⟩
  rw [Short.generates ok,class_group gen closed h]
  infer_instance

variable {N : Subgroup G} [N.Normal] (q : Quasi N)
    (hit : ∃ x : N, x.val ∈ W ∧ x ∉ center N)
include q hit

theorem has_row : ∃ T ∈ classRows member S W, groupOf T = N := by
  obtain ⟨x,h,nc⟩ := hit
  obtain ⟨U,m,e⟩ := List.mem_flatten.mp (reach gen closed _ h)
  refine ⟨select member U,List.mem_map_of_mem m,?_⟩
  rw [Short.generates ok]
  obtain ⟨y,t,rfl⟩ := select_class gen closed m
  rw [class_group gen closed t]
  obtain ⟨g,b⟩ := (class_iff gen closed t).mp e
  apply le_antisymm
  · apply normalClosure_le_normal
    have v := (inferInstance : N.Normal).conj_mem _ x.property g⁻¹
    rw [←b] at v
    exact Set.singleton_subset_iff.mpr (by simpa [mul_assoc] using v)
  · rw [←class_group gen closed t]
    exact contains q (by rw [class_group gen closed t]; infer_instance)
      (subset_closure e) nc

variable {score : List G → ℕ} (exactOrder : ∀ L, score L = Nat.card (groupOf L))
    (cap : Nat.card (center N)*N.index ≤ r) (high : r < Nat.card N)

include exactOrder cap high in
theorem best_row :
    let L := classRows member S W
    let T := pick score r L
    groupOf T = N ∧ (∀ x ∈ T, x ∈ W) ∧ 2^T.length ≤ Nat.card G := by
  obtain ⟨U,u,e⟩ := has_row ok gen closed q hit
  obtain ⟨m,h,f⟩ := pick_cost u (show r < score U by rwa [exactOrder,e])
  obtain ⟨n,i,l⟩ := one_row ok gen closed m
  rw [exactOrder] at h
  rw [exactOrder,exactOrder,e] at f
  exact ⟨identified q n cap h f,i,l⟩

end QIso.SmallMove


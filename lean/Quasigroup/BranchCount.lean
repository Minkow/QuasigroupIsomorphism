import Quasigroup.BranchMerge

/-! Size of the merged reply. Each extra nonempty branch costs at
most one generator. The restriction list itself is obtained by
Schreier steps on the supplied generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Glue Short Schreier
universe u v
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  (P : Patch G M) (w : M) (H : Subgroup G)

theorem differences_bound (u : G) (t : List (G × Set G)) : (differences u t).ncard ≤ t.length := by
  let D := t.map fun z => u⁻¹*z.1
  have e : differences u t = (D.toFinset : Set G) := Set.ext fun _ => List.mem_toFinset.symm
  rw [e,Set.ncard_coe_finset]
  exact D.toFinset_card_le.trans_eq (List.length_map _)

variable (solve : ∀ v, (P.on H).Solution v) (L : List G)

theorem hits_bound : (P.hits w H solve L).length ≤ L.length :=
  List.length_filterMap_le _ _

theorem gather_size [Finite G] {b : ℕ} (lim : ∀ v, (solve v).val.number ≤ b) :
    (gather (P.hits w H solve L)).number ≤ b + (L.length-1) := by
  have length := P.hits_bound w H solve L
  cases e : P.hits w H solve L with
  | nil => exact Nat.zero_le _
  | cons y T =>
    obtain ⟨u,A⟩ := y
    rw [e,List.length_cons] at length
    have m : (u,A) ∈ P.hits w H solve L := by rw [e]; exact .head _
    obtain ⟨t,_,h⟩ := List.mem_filterMap.mp m
    unfold branch at h
    have l := lim (P.reset t w)
    cases q : (solve (P.reset t w)).val with
    | no => rw [q] at h; contradiction
    | yes v B =>
      rw [q] at h l
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      apply (Set.ncard_union_le _ _).trans
      exact Nat.add_le_add ((Set.ncard_image_le (Set.toFinite _)).trans l)
        ((differences_bound _ _).trans (by omega))

variable {S : List G} {test : G → Bool} {b : ℕ}

def subgroupList (S : List G) (h : groupOf S = H) : List H :=
  S.attach.map fun g => ⟨g.val,by rw [← h]; exact Subgroup.subset_closure g.property⟩

theorem subgroup_gen (h : groupOf S = H) : groupOf (subgroupList H S h) = ⊤ := by
  have eq : {x | x ∈ subgroupList H S h} = H.subtype ⁻¹' {g | g ∈ S} := by
    ext x
    change x ∈ subgroupList H S h ↔ x.val ∈ S
    constructor
    · intro m
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp m
      exact g.property
    intro hx
    exact List.mem_map.mpr ⟨⟨x.val,hx⟩,List.mem_attach _ _,rfl⟩
  rw [groupOf,eq]
  exact subtype_generates H h

theorem subgroup_length (h : groupOf S = H) : (subgroupList H S h).length = S.length := by
  simp [subgroupList]

end QIso.Gluing.Patch

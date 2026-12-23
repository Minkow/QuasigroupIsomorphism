import Quasigroup.ResidualScanPolicy

/-! The number of restricted calls for a digit is the live relative index. Even if the cut is nonnormal, all cosets in the actual intersection occur exactly once. -/
noncomputable section
set_option autoImplicit false
namespace QIso.ResidualScan
open Short Schreier Subgroup Gluing Gluing.Calls
universe u
variable {G : Type u} [Group G] [Finite G]
    {H J : Subgroup G} {b : ℕ}
    {test : G → Bool} (hit : ∀ g, test g = true ↔ g ∈ H)
    {member : G → List G → Bool} (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)
    (bound : H.index ≤ b)
set_option maxHeartbeats 610000

omit [Finite G] in
theorem lower (q : Split H J b) : (H.subgroupOf J).index ≤ q.reps.length := by
  let f := fun i : Fin q.reps.length =>
    (QuotientGroup.mk (q.reps.get i) : J ⧸ H.subgroupOf J)
  have h : Function.Surjective f := by
    intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨t,m,k⟩ := q.cover g
    obtain ⟨i,rfl⟩ := List.get_of_mem m
    exact ⟨i,(QuotientGroup.eq (s := H.subgroupOf J)).mpr k⟩
  rw [Subgroup.index_eq_card]
  exact (Nat.card_le_card_of_surjective f h).trans_eq (Nat.card_fin _)

theorem unpack {A B : Prop} {V : Type u} (f : A → B → V) (o : A ∧ B) :
    And.rec (motive := fun _ => V) f o = f o.1 o.2 := by
  cases o; rfl

include hit ok bound in
theorem index (U : List J) (gen : groupOf U = ⊤) :
    (partition H U hit ok bound gen).reps.length = (H.subgroupOf J).index := by
  let t := fun x : J => test x.val
  have v : ∀ x, t x = true ↔ x ∈ H.subgroupOf J := fun x => hit x.val
  have a := (closed v (relative H U bound)).1
  have p : Small (groupOf U) (H.subgroupOf J) (H.subgroupOf J).index := by
    refine by_values (fun x : J => (x : J ⧸ H.subgroupOf J))
      (Subgroup.index_eq_card _).ge ?_
    exact fun x _ y _ eq => (QuotientGroup.eq (s := H.subgroupOf J)).mp eq.symm
  refine le_antisymm ?_ (lower _)
  unfold partition
  dsimp only
  rw [unpack]
  exact p (tour t U b) a.inside a.unique

end QIso.ResidualScan


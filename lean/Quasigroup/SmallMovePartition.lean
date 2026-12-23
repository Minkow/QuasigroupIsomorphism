import Quasigroup.SmallMoveConjugates

/-! Partition the whole pool into conjugacy classes. A representative is expanded only if it has not yet been seen. The sum of orbit lengths is at most the pool length. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {S T W : List G} {b r k : ℕ}
    {member : G → List G → Bool} (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

variable [DecidableEq G]

def classes (S : List G) (b : ℕ) : List G → List (List G)
  | [] => []
  | x :: U =>
    let L := classes S b U
    if x ∈ L.flatten then L else conjugates S b x :: L

variable [Finite G] (gen : groupOf S = ⊤) (closed : stable W)
include gen closed

theorem class_partition {U : List G} (sub : ∀ x ∈ U, x ∈ W) :
    let L := classes S W.length U
    L.flatten.Nodup ∧ (∀ x ∈ U, x ∈ L.flatten) ∧
      ∀ T ∈ L, ∃ y ∈ U, T = conjugates S W.length y := by
  induction U with
  | nil => simp [classes]
  | cons x U ih =>
    have a := sub x List.mem_cons_self
    have v {y : G} (h : y ∈ U) := sub y (List.mem_cons_of_mem _ h)
    obtain ⟨d,c,e⟩ := ih (fun _ h => v h)
    let L := classes S W.length U
    have z (T : List G) (h : T ∈ L) : ∃ y ∈ x::U, T = conjugates S W.length y := by
      obtain ⟨y,m,k⟩ := e T h
      exact ⟨y,List.mem_cons_of_mem _ m,k⟩
    rw [classes]
    dsimp only
    by_cases old : x ∈ L.flatten
    · rw [if_pos old]
      exact ⟨d,List.forall_mem_cons.mpr ⟨old,c⟩,z⟩
    rw [if_neg old,List.flatten_cons]
    refine ⟨List.nodup_append.mpr ⟨conjugates_nodup ..,d,?_⟩,
      List.forall_mem_cons.mpr
        ⟨List.mem_append_left _ (self_class gen closed a),
          fun y m => List.mem_append_right _ (c y m)⟩,?_⟩
    · intro y hy y' h same
      subst y'
      obtain ⟨g,rfl⟩ := (class_iff gen closed a).mp hy
      obtain ⟨T,k,p⟩ := List.mem_flatten.mp h
      obtain ⟨t,l,rfl⟩ := e T k
      have u := class_stable gen closed (v l) _ p g⁻¹
      apply old
      exact List.mem_flatten.mpr ⟨_,k,by simpa [mul_assoc] using u⟩
    intro T m
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨x,List.mem_cons_self,rfl⟩
    exact z T h

theorem reach (x : G) (m : x ∈ W) : x ∈ (classes S W.length W).flatten :=
  (class_partition gen closed (U := W) (fun _ t => t)).2.1 x m

theorem select_class (h : T ∈ classes S W.length W) :
    ∃ y ∈ W, T = conjugates S W.length y :=
  (class_partition gen closed (U := W) (fun _ t => t)).2.2 T h

theorem total_length : (classes S W.length W).flatten.length ≤ W.length := by
  have d := (class_partition gen closed (U := W) (fun _ t => t)).1
  rw [← List.toFinset_card_of_nodup d]
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le W)
  intro x mx
  obtain ⟨T,t,h⟩ := List.mem_flatten.mp (List.mem_toFinset.mp mx)
  obtain ⟨y,m,rfl⟩ := select_class gen closed t
  exact List.mem_toFinset.mpr (class_sub gen closed m h)

end QIso.SmallMove


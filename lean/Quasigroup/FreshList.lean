import Quasigroup.RankTools

/-! Lists independent over a fixed finite set of parameters. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
variable {A : Type*} [DecidableEq A] {R : Rank A} {V W U : List A} {S T : Finset A}
    {x : A}

def Adds (R : Rank A) (S : Finset A) (V : List A) :=
  R.r (V.toFinset ∪ S) = V.length + R.r S

@[simp] theorem adds_nil (R : Rank A) (S : Finset A) : R.Adds S [] := by simp [Adds]

theorem list_cost (R : Rank A) (S : Finset A) (V : List A) :
    R.r (V.toFinset ∪ S) ≤ V.length + R.r S := by
  rw [union_comm,add_comm]
  exact (R.union_bound _ _).trans (Nat.add_le_add_left V.toFinset_card_le _)

theorem adds_append : R.Adds S (V ++ W) ↔ R.Adds S W ∧ R.Adds (W.toFinset ∪ S) V := by
  unfold Adds
  rw [List.toFinset_append,union_assoc,List.length_append]
  have h := R.list_cost S W
  have h' := R.list_cost (W.toFinset ∪ S) V
  omega

theorem adds_one : R.Adds S [x] ↔ ¬ R.Has S x := by
  have h := R.one_more S x
  have l := R.mono (subset_insert x S)
  simp only [Adds,List.toFinset_cons,List.toFinset_nil,insert_union,empty_union,List.length_cons,
    List.length_nil,Has]
  omega

theorem adds_cons : R.Adds S (x::V) ↔ R.Adds S V ∧ ¬R.Has (V.toFinset ∪ S) x := by
  change R.Adds S ([x] ++ V) ↔ _
  rw [adds_append,adds_one]

theorem Adds.perm (h : R.Adds S V) (p : V.Perm W) : R.Adds S W := by
  have he : V.toFinset = W.toFinset := Finset.ext fun _ => by
    rw [List.mem_toFinset,List.mem_toFinset]
    exact p.mem_iff
  rwa [Adds,← he,← p.length_eq]

theorem Adds.swap (h : R.Adds S (V ++ W)) : R.Adds S (W ++ V) :=
  h.perm List.perm_append_comm

theorem Adds.tail (h : R.Adds S (V ++ W)) : R.Adds S W := (adds_append.mp h).1

theorem Adds.prefix (h : R.Adds S (V ++ W)) : R.Adds S V := h.swap.tail

theorem Adds.weaken (h : R.Adds S V) (le : T ⊆ S) : R.Adds T V := by
  induction V with
  | nil => exact adds_nil _ _
  | cons x V ih =>
    rw [adds_cons] at h ⊢
    exact ⟨ih h.1,fun bad => h.2 (bad.up (union_subset_union (Subset.refl _) le))⟩

theorem Adds.first (h : R.Adds S (x::V)) : ¬R.Has (V.toFinset ∪ S) x :=
  (adds_cons.mp h).2

theorem Adds.out (h : R.Adds S (x::V)) : x ∉ V.toFinset ∪ S := fun hx => h.first (R.member hx)

theorem Adds.drop (h : R.Adds S (x::V)) : R.Adds S V := (adds_cons.mp h).1

theorem Adds.drop_keep (h : R.Adds S (x::V)) : R.Adds (insert x S) V := by
  have e := (adds_append.mp (Adds.swap (V := [x]) (W := V) h)).2
  simpa using e

theorem Adds.merge (h : R.Adds S V) (new : R.Adds (V.toFinset ∪ S) W) :
    R.Adds S (W ++ V) := adds_append.mpr ⟨h,new⟩

theorem Adds.avoids (h : R.Adds S V) {x : A} (hx : x ∈ V) : x ∉ S := by
  induction V with
  | nil => simp at hx
  | cons y V ih =>
    rcases List.mem_cons.mp hx with rfl|h'
    · exact fun he => h.out (mem_union_right _ he)
    · exact ih h.drop h'

theorem choose_list (R : Rank A) (D S : Finset A) (n : ℕ) (room : n+S.card ≤ R.r D) :
    ∃ V : List A, V.length = n ∧ R.Adds S V ∧ V.toFinset ⊆ D := by
  induction n with
  | zero => exact ⟨[],rfl,adds_nil _ _,by simp⟩
  | succ n ih =>
    obtain ⟨V,hv,good,sub⟩ := ih (by omega)
    have small : (V.toFinset ∪ S).card < R.r D := by
      have := V.toFinset_card_le
      have := card_union_le V.toFinset S
      omega
    obtain ⟨a,ha,fresh⟩ := R.large le_rfl small
    exact ⟨a::V,by simp [hv],adds_cons.mpr ⟨good,fresh⟩,by
      rw [List.toFinset_cons]
      exact insert_subset ha sub⟩

end QIso.Geometry.Rank

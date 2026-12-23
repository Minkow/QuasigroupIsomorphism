import Quasigroup.RowActions
import Quasigroup.SimpleNetwork

/-! The final row kernel inherits all two-point implications. A
triple may repeat batches or include points in the permanent class. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active
universe u v w t r
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a h : ℕ}
    {K : V.Names → Type v} [∀ i, Group (K i)]
    {M : V.Names → Type w} [∀ i, Group (M i)]

instance strips (V : Family P) (a : ℕ) : Nonempty (V.Strip a) :=
  ⟨⟨∅,empty_subset _,by simp⟩⟩

variable {A : V.Groups a K} [Subsingleton (K V.zero)]

theorem Maintains.determines (r : Maintains A) {i : V.Names} {D : Finset V.Names}
    (valid : D ⊆ V.active) (cap : D.card+1 ≤ a) (known : V.implies D i)
    (x y : A.kernel) (agree : ∀ j ∈ D, x.val j = y.val j) : x.val i = y.val i := by
  by_cases old : i = V.zero
  · subst i; exact Subsingleton.elim _ _
  by_cases h : i ∈ D
  · exact agree _ h
  let j : V.Strip a := ⟨insert i D,insert_subset_iff.mpr ⟨mem_erase.mpr ⟨old,mem_univ _⟩,valid⟩,
    (card_insert_le _ _).trans cap⟩
  let o : ↥j.val := ⟨i,mem_insert_self _ _⟩
  have f := r j o (by
    change V.implies ((insert i D).erase i) i
    rw [erase_insert h]
    exact known)
  have e := f.coset_unique (a := 1)
    (((A.one_iff _).mpr ((A.member _).mp x.property)) j)
    (((A.one_iff _).mpr ((A.member _).mp y.property)) j)
    (fun k hk => agree k.val ((mem_insert.mp k.property).resolve_left
      (fun t => hk (Subtype.ext t))))
  exact congrFun e o

theorem Maintains.operation (r : Maintains A) (enough : 3 ≤ a) (s t : A.kernel)
    (slot : Slot) (y z : α)
    (hy : s.val (V.label y) = t.val (V.label y))
    (hz : s.val (V.label z) = t.val (V.label z)) :
    s.val (V.label (slot.eval P y z)) = t.val (V.label (slot.eval P y z)) := by
  let B : Finset α := {y,z}
  have n : (V.names B).card + 1 ≤ a :=
    (Nat.add_le_add_right ((V.names_size B).trans
      (show B.card ≤ 2 from (card_insert_le _ _).trans (by simp))) 1).trans enough
  have op := V.operation slot y z (V.names B)
    (V.includes B (mem_insert_self _ _)) (V.includes B (mem_insert_of_mem (mem_singleton_self _)))
  apply r.determines (V.valid B) n op s t
  intro i hi
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_erase.mp hi).2
  rcases mem_insert.mp hu with rfl | m
  · exact hy
  rw [mem_singleton.mp m]
  exact hz

theorem Maintains.two (r : Maintains A) (enough : 3 ≤ a) (s t : A.kernel) (x y : α)
    (hy : s.val (V.label y) = t.val (V.label y))
    (hz : s.val (V.label (P.mul x y)) = t.val (V.label (P.mul x y))) :
    s.val (V.label x) = t.val (V.label x) := by
  have eq := r.operation enough s t .first y (P.mul x y) hy hz
  rwa [show Slot.eval P .first y (P.mul x y) = x from (P.Rgt y).symm_apply_apply x] at eq

end QIso.Glue.Family

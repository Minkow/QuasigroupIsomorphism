import Quasigroup.RowActions
import Quasigroup.Cover

/-! One ternary row suffices to propagate vanishing through a product or either division, with no new constraint at a repeated or permanent output. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreTrail
open Finset Module Gluing Glue Glue.Family
universe u v w
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {h a : ℕ}
    {k : Type v} [Field k] {E : V.Names → Type w} [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)] {L : V.Equations a k E}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 16500

def Forces (L : V.Equations a k E) (U : Finset V.Names) (R : Finset (V.Strip a)) (i : V.Names) :=
  ∀ x : Space E, (∀ t ∈ U, x t = 0) → (∀ j ∈ R, L.boundary x j = 0) → x i = 0

variable (r : Retained L) (size : 3 ≤ a)
include r in
theorem one {D : Finset V.Names} {i : V.Names} (valid : D ⊆ V.active)
    (few : D.card + 1 ≤ a) (det : V.implies D i) :
    ∃ j : V.Strip a, ∀ x : Space E, x V.zero = 0 → (∀ t ∈ D, x t = 0) →
      L.boundary x j = 0 → x i = 0 := by
  let empty : V.Strip a := ⟨∅,empty_subset _,by simp⟩
  by_cases hi : i = V.zero
  · exact ⟨empty,fun _ e _ _ => hi.symm ▸ e⟩
  by_cases old : i ∈ D
  · exact ⟨empty,fun _ _ e _ => e _ old⟩
  let j : V.Strip a := ⟨insert i D,insert_subset_iff.mpr
    ⟨mem_erase.mpr ⟨hi,mem_univ _⟩,valid⟩,(card_insert_le _ _).trans few⟩
  have mem : i ∈ j.val := mem_insert_self _ _
  refine ⟨j,fun x _ z b => ?_⟩
  have eq := r j i mem (by
    change V.implies ((insert i D).erase i) i
    rwa [erase_insert old]) (read k E j.val x) ((Submodule.Quotient.mk_eq_zero _).mp b)
    (fun t ne => z _ ((mem_insert.mp t.property).resolve_left ne))
  exact congrFun eq ⟨i,mem⟩

include r size in
theorem edge (op : Slot) (x y : α) :
    ∃ j : V.Strip a, ∀ v : Space E, v V.zero = 0 → v (V.label x) = 0 →
      v (V.label y) = 0 → L.boundary v j = 0 → v (V.label (op.eval P x y)) = 0 := by
  let B : Finset α := {x,y}
  have few : (V.names B).card+1 ≤ a :=
    (Nat.add_le_add_right ((V.names_size B).trans
      (show B.card ≤ 2 from (card_insert_le _ _).trans (by simp))) 1).trans size
  obtain ⟨j,hj⟩ := one r (V.valid B) few (V.operation op x y (V.names B)
    (V.includes B (mem_insert_self _ _)) (V.includes B (mem_insert_of_mem (mem_singleton_self _))))
  refine ⟨j,fun v o hx hy => hj v o ?_⟩
  intro i hi
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_erase.mp hi).2
  rcases mem_insert.mp hu with rfl | m
  · exact hx
  rw [mem_singleton.mp m]
  exact hy

end QIso.FibreTrail


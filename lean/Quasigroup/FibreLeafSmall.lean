import Quasigroup.FibreDriveDivide

/-! A semantic existence proof of a small generator list. No search complexity follows from this proof. The driver can use a separate implementation of the projection operation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLeaf
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
open FibreDrive

variable {G : Type u} [Group G] [Finite G]

structure Small (P : Set G) where
  state : State G
  ok : (reply state).Correct (fun x => x ∈ P)
  thin : 2^FibreLift.width state ≤ Nat.card G

def list (P : Set G) := (Set.toFinite P).toFinset.toList

omit [Group G] in
theorem list_eq (P : Set G) : {x | x ∈ list P} = P :=
  Set.ext fun _ => by simp [list]

theorem short (U : Subgroup G) : ∃ L : List G, groupOf L = U ∧ 2^L.length ≤ Nat.card G := by
  let test (g : G) (L : List G) := decide (g ∈ groupOf L)
  have ok : ∀ g L, test g L = true ↔ g ∈ groupOf L := fun _ _ => decide_eq_true_iff
  refine ⟨Short.select test (list U),?_,(Short.short ok _).trans
    (Nat.card_le_card_of_injective _ Subtype.val_injective)⟩
  rw [Short.generates ok,groupOf,list_eq,Subgroup.closure_eq]

theorem small (P : Set G) (closed : Consistency.Closed P) : Nonempty (Small P) := by
  rcases P.eq_empty_or_nonempty with h | ⟨x,h⟩
  · refine ⟨none,Reply.rejected.mpr ?_,?_⟩
    · simp [h]
    simpa only [FibreLift.width,pow_zero] using (show 1 ≤ Nat.card G from Nat.card_pos)
  obtain ⟨U,e⟩ := closed.coset_of_mem h
  obtain ⟨L,f,t⟩ := short U
  rw [←f] at e
  exact ⟨some (x,L),Set.ext_iff.mp e,t⟩

end QIso.FibreLeaf


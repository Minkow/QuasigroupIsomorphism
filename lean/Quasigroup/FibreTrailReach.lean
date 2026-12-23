import Quasigroup.FibreTrailGrow

/-! Two short histories and one right division determine any coordinate using rows of arity at most three. The root set is common to all coordinates. -/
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

variable [DecidableEq α] (r : Retained L) (size : 3 ≤ a) {G : Finset V.Names}
    (old : V.zero ∈ G) (A : Finset α) (start : ∀ x ∈ A, V.label x ∈ G)
include r size old start

theorem reach (cover : 2^h*A.card ≥ Fintype.card α) :
    ∃ S : Finset V.Names, S.card ≤ h ∧ ∀ i, ∃ R : Finset (V.Strip a),
      R.card ≤ 2*h+1 ∧ Forces L (G ∪ S) R i := by
  letI : Nonempty α := ⟨V.H.present.choose⟩
  obtain ⟨S,U,few,b,w⟩ := grow r size old A start h
  have big := Table.more_than_half A U h cover b
  refine ⟨S,few,?_⟩
  intro i
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
  obtain ⟨y,hy,hxy⟩ := P.majority U big x
  obtain ⟨R₁,b₁,t₁⟩ := w _ hy
  obtain ⟨R₂,b₂,t₂⟩ := w _ hxy
  obtain ⟨j,t⟩ := edge r size .first y (P.mul x y)
  refine ⟨insert j (R₁ ∪ R₂),?_,?_⟩
  · exact (card_insert_le _ _).trans (by have := card_union_le R₁ R₂; omega)
  intro v z e
  have yy := t₁ v z (fun _ m => e _ (mem_insert_of_mem (mem_union_left _ m)))
  have xy := t₂ v z (fun _ m => e _ (mem_insert_of_mem (mem_union_right _ m)))
  have out := t v (z _ (mem_union_left _ old)) yy xy (e j (mem_insert_self _ _))
  rwa [show Slot.eval P .first y (P.mul x y) = x from (P.Rgt y).symm_apply_apply x] at out

end QIso.FibreTrail


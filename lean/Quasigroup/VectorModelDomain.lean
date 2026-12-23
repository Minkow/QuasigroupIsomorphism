import Quasigroup.VectorModelRestore

/-! The abelian group in the column model is a quotient of the translation subgroup. It is never charged by the size of the ambient space of all vectors. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {n : ℕ} [NeZero n] {G : Type u} [Group G] {X : Type v} [MulAction G X]
    [DecidableEq X] [Fintype X] {Z : Type t} [LinearOrder Z] {S : List G} {B : Deck X}
set_option maxHeartbeats 780000

def lift (c : Certified n B S) (g : groupOf S) :
    ↥(vectors S (PhaseScan.offset (n := n) (B := B) (S := S))) :=
  ⟨_,(c.image.span _).mpr ⟨g.val,g.property,rfl⟩⟩

theorem onto (c : Certified n B S) : Function.Surjective (lift c) := by
  intro v
  obtain ⟨g,m,t⟩ := (c.image.span _).mp v.property
  exact ⟨⟨g,m⟩,Subtype.ext t⟩

theorem domain [Finite G] (c : Certified n B S) :
    Nat.card ↥(vectors S (PhaseScan.offset (n := n) (B := B) (S := S))) ≤ Nat.card G :=
  (Nat.card_le_card_of_surjective (lift c) (onto c)).trans
    (Nat.card_le_card_of_injective (groupOf S).subtype Subtype.val_injective)

end QIso.VectorModel


import Quasigroup.VectorModelCertificate
import Quasigroup.VectorModelDeck

/-! Build the deck of all valid signed tuples and residues by testing the stored columns. The character domain never has to be enumerated. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {n : ℕ} [NeZero n] {G : Type u} [Group G] {X : Type v} [MulAction G X]
    [DecidableEq X] [Fintype X] {Z : Type t} [LinearOrder Z] {S : List G} {B : Deck X}
set_option maxHeartbeats 780000

variable (c : Certified n B S) {V : Type r} [AddCommGroup V] [DecidableEq V]
    (f : ZMod n →+ V)

theorem relation_iff (e : Eight (PhaseScan.Index n B S)) :
    PhaseScan.valid f e = true ↔ delta ((device c).reduce f).L e = 0 := by
  rw [device,PhaseScan.relation (PhaseScan.lower (layer c.image) f),PhaseScan.valid,List.all_eq_true]
  constructor
  · intro h g m
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp m
    have v := of_decide_eq_true (h k (List.mem_finRange k))
    rw [c.columns] at v
    exact v
  · intro h k _
    rw [c.columns]
    exact decide_eq_true (h _ (List.get_mem S k))

def tests : Deck ((device c).reduce f).Test :=
  restrict (tuples (PhaseScan.positions n B S)) _ (PhaseScan.valid f) (relation_iff c f)

def axis (D : Deck V) : Deck ((device c).reduce f).Axis :=
  product (tests c f) D

variable {K : Type l} {D : K → Type r} [∀ k, AddCommGroup (D k)] [∀ k, DecidableEq (D k)]
    (φ : ∀ k, ZMod n →+ D k) (O : Deck K) (U : ∀ k, Deck (D k))

def points : Deck ((device c).Points φ) :=
  sum (PhaseScan.positions n B S) (sigma O fun k => axis c (φ k) (U k))

end QIso.VectorModel


import Quasigroup.PhaseScanPropagation
import Quasigroup.PositionTour

/-! A closed walk must accumulate zero. Only the generators of the stabilizer in the decorated group have to be tested. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

def Stays (x : X) (S : List G) (L : List (ZMod n)) : Prop :=
  ∀ p ∈ groupOf (marks S L), p.1 • x = x → p.2 = 1

omit [NeZero n] in
theorem Fits.stays (h : Fits x S L) : Stays x S L := by
  obtain ⟨e,f,h⟩ := h
  intro p hp hx
  have v := h.word e hp x (start S x)
  rw [hx] at v
  change p.2.toAdd = (0 : ZMod n)
  exact add_right_cancel (v.symm.trans (zero_add _).symm)

def move (G : Type u) [Group G] (n : ℕ) (X : Type v) [MulAction G X] :
    MulAction (Mark G n) X :=
  MulAction.compHom X (MonoidHom.fst G (Multiplicative (ZMod n)))

attribute [local instance] move

variable [DecidableEq X] [Fintype X]

def test (x : X) (S : List G) (L : List (ZMod n)) : Bool :=
  (Position.generators (marks S L) x).all fun p => decide (p.2 = 1)

omit [NeZero n] in
theorem test_iff : test x S L = true ↔ Stays x S L := by
  simp only [test,List.all_eq_true,decide_eq_true_eq]
  let t := Position.generators (marks S L) x
  let χ := MonoidHom.snd G (Multiplicative (ZMod n))
  have h : (∀ p ∈ t, p ∈ χ.ker) ↔ groupOf t ≤ χ.ker := by
    rw [groupOf,Subgroup.closure_le]
    exact Iff.rfl
  change (∀ p ∈ t, p ∈ χ.ker) ↔ Stays x S L
  rw [h,show groupOf t = _ from Position.stab (marks S L) x]
  exact ⟨fun e p hp hx => e ⟨hp,hx⟩, fun e p hp => e p hp.1 hp.2⟩

end QIso.PhaseScan


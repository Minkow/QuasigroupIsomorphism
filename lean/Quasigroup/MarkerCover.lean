import Quasigroup.DetectionTail

/-! Combine marker families from different factors before passing to
the current subquotient. The larger of the two order bounds suffices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Moving
open Subgroup
universe u v w i j
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {s r g : G} {P H : Subgroup G}

structure Cover (p : ℕ) [Fact p.Prime] (cost : ℕ) (H B K : Subgroup G) where
  I : Type i
  U : I → Subgroup G
  a : I → G
  spans : B ≤ iSup U
  small : ∀ i, a i ∈ K
  mark : ∀ i, Marker p H (U i) (a i)
  cap : ∀ i, Nat.card (U i) ≤ cost

namespace Cover
variable {cost idx : ℕ} {B K D L : Subgroup G}

def join (T : Cover p cost H B K) (R : Cover p cost H D L) :
    Cover p cost H (B ⊔ D) (K ⊔ L) where
  I := T.I ⊕ R.I
  U := Sum.elim T.U R.U
  a := Sum.elim T.a R.a
  spans := sup_le (T.spans.trans (iSup_le fun i => le_iSup (Sum.elim T.U R.U) (.inl i)))
    (R.spans.trans (iSup_le fun i => le_iSup (Sum.elim T.U R.U) (.inr i)))
  small := by
    rintro (i|j)
    · exact (show K ≤ K ⊔ L from le_sup_left) (T.small i)
    exact (show L ≤ K ⊔ L from le_sup_right) (R.small j)
  mark := by
    rintro (i|j)
    · exact T.mark i
    exact R.mark j
  cap := by
    rintro (i|j)
    · exact T.cap i
    exact R.cap j

open Detection Gluing Module
variable (T : Cover p cost H H K) (price : H.index ≤ idx) (unit : p ≤ cost)

def blocks : Blocks G p cost idx where
  H := H
  price := price
  small := unit
  I := T.I
  U := T.U
  a := T.a
  cover := T.spans
  mark := T.mark
  size := T.cap
  left := H
  right := K
  generate := by rw [Subgroup.closure_eq]
  express i := by rw [Subgroup.closure_eq]; exact T.small i

def flag [Finite G] {M : Type v} [AddCommGroup M] [Module (ZMod p) M]
    [DistribMulAction G M] [Finite M] {D : AddSubgroup M} {n : ℕ}
    (h : InvariantUnder G D) (dim : finrank (ZMod p) M ≤ n)
    (zero : ∀ g ∈ H, ∀ f ∈ K, Silent D g f) : Tail h n cost idx :=
  (T.blocks price unit).short h dim zero

end Cover

end QIso.Moving

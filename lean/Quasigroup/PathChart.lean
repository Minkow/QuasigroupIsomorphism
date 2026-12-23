import Quasigroup.Words
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

/-! Compressing the cycle argument: break the first edge. One can then
peel in increasing order. No arbitrary spanning-forest or circuit
representation is needed, and edge identifiers need not have distinct values. -/
namespace QIso.Geometry
open Finset
variable {X : Type*} [DecidableEq X]

namespace Rank
variable (R : Rank X)

/-- The hypotheses are just the two inclusions of one local span in
the other and recovery of a fresh vertex. A zero sum may be recorded
as a loop c. -/
theorem splice (S D : Finset X) (a b c t : X)
    (hsub : insert c S ⊆ D)
    (fresh : R.r D < R.r (insert t D))
    (leaf : R.r (insert t (insert a D)) = R.r (insert a D))
    (h₁ : R.r {c,a,b} = R.r {a,b}) (h₂ : R.r {b,a,c} = R.r {a,c}) :
    R.r (insert a (insert b S)) = R.r (insert c S) + 1 := by
  have he := R.fresh_edge hsub fresh leaf
  have h₃ := R.span_mono (show ({a,b} : Finset X) ⊆ insert a (insert b S) by simp) h₁
  have h₄ := R.span_mono (show ({a,c} : Finset X) ⊆ insert a (insert c S) by simp) h₂
  rw [insert_comm c a, insert_comm c b, insert_comm a b] at h₃
  rw [← h₃, h₄,he]

theorem peeling_smaller {E B C : Finset X} (h : R.CanPeel E B) (hs : C ⊆ B) :
    R.CanPeel E C := by
  intro U hu hn
  obtain ⟨e,he,t,D,hD,hf,hr⟩ := h U hu hn
  exact ⟨e,he,t,D,(union_subset_union (Subset.refl _) hs).trans hD,hf,hr⟩

end Rank

/-- The first edge has its start vertex available. Every subsequent edge
can recover its own start from a background containing the later edges
and the entire other path. All rank hypotheses concern occurrence sets. -/
structure PathChart (m n : ℕ) where
  R : Rank ℕ
  Q : Finset ℕ
  b : ℕ
  mpos : 0 < m
  qsize : Q.card = n
  bnew : b ∉ range m
  nonloop : R.r {b} = 1
  dep : R.r (insert b (range m)) < m+1
  leaf : ∀ i < m, ∃ t D,
    (∀ j < m, i < j → j ∈ D) ∧
    (0 < i → insert b Q ⊆ D) ∧
    R.r D < R.r (insert t D) ∧ R.r (insert t (insert i D)) = R.r (insert i D)

namespace PathChart
variable {m n : ℕ} (P : PathChart m n)

theorem peel_tail : P.R.CanPeel ((range m).erase 0) (insert P.b P.Q) := by
  intro U hU hn
  let i := U.min' hn
  have hi : i ∈ U := min'_mem _ _
  obtain ⟨hnz,hm⟩ := mem_erase.mp (hU hi)
  obtain ⟨t,D,hj,hp,hf,hr⟩ := P.leaf i (mem_range.mp hm)
  refine ⟨i,hi,t,D,union_subset ?_ (hp (Nat.pos_of_ne_zero hnz)),hf,hr⟩
  intro j h
  obtain ⟨hne,hmem⟩ := mem_erase.mp h
  exact hj _ (mem_range.mp (mem_erase.mp (hU hmem)).2) (lt_of_le_of_ne (min'_le _ _ hmem) hne.symm)

theorem tail_rank : P.R.r ((range m).erase 0) = m-1 := by
  have ht := P.R.peel _ _ (P.R.peeling_smaller P.peel_tail (empty_subset _))
  have hz := P.R.cap ∅
  rw [card_empty] at hz
  rw [union_empty, card_erase_of_mem (mem_range.mpr P.mpos), card_range] at ht
  omega

theorem path_rank : P.R.r (range m) = (range m).card := by
  obtain ⟨t,D,hj,_,hf,hr⟩ := P.leaf 0 P.mpos
  have hs : (range m).erase 0 ⊆ D := fun j h => hj j
    (mem_range.mp (mem_erase.mp h).2) (Nat.pos_of_ne_zero (mem_erase.mp h).1)
  have hw := P.R.fresh_edge hs hf hr
  rw [insert_erase (mem_range.mpr P.mpos), P.tail_rank] at hw
  rw [hw, card_range, Nat.sub_add_cancel P.mpos]

theorem broken_rank : P.R.r (insert P.b ((range m).erase 0)) = (range m).card := by
  have ht := P.R.peel _ _ (P.R.peeling_smaller P.peel_tail
    (show ({P.b} : Finset ℕ) ⊆ insert P.b P.Q by simp))
  rw [union_comm, singleton_union, P.nonloop, card_erase_of_mem (mem_range.mpr P.mpos),
    card_range, Nat.sub_add_cancel P.mpos] at ht
  rwa [card_range]

def toChord : ChordData m n where
  R := P.R
  P := range m
  Q := P.Q
  b := P.b
  e := 0
  sizeP := card_range _
  sizeQ := P.qsize
  he := mem_range.mpr P.mpos
  hb := P.bnew
  path := P.path_rank
  broken := P.broken_rank
  dep := by rw [card_insert_of_notMem P.bnew, card_range]; exact P.dep
  peel := P.peel_tail

theorem exact_rank :
    P.R.r (range m ∪ P.Q) = (m - 1) + P.R.r (insert P.b P.Q) := by
  let h := P.toChord
  simpa only [card_range] using P.R.common_chord (range m) P.Q P.b 0
    h.he P.bnew P.path_rank P.broken_rank h.dep P.peel_tail

end PathChart

section Local
variable {V : Type*} [AddCommGroup V]

def step (a b v : V) := b-a+v

theorem recover_start (a b v : V) : b+v-step a b v = a := by unfold step; abel
theorem recover_end (a b v : V) : step a b v+a-v = b := by unfold step; abel
theorem merge_step (a b c v w : V) : step a b v + step b c w = step a c (v+w) := by
  unfold step
  abel
theorem swap_step (a b b' c v w : V) :
    step a b v + step b c w = step a b' w + step b' c v := by
  rw [merge_step, merge_step, add_comm v w]
theorem two_cycle (a b v w : V) : step a b v + step b a w = v+w := by
  rw [merge_step, step, sub_self, zero_add]
end Local
end QIso.Geometry

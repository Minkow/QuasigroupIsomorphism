import Quasigroup.MarkedRename

/-! Truncated rank is determined by the closure tests on the
proper prefixes. This permits different greedy orders on the two sides. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Marked
open Rank Finset
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {A : Finset X} {B : Finset Y} {s n : ℕ} {w : Marked A B}
    {D : Stable A s} {E : Stable B s} (h : w.Related D.F E.F)

include h

theorem test (cap : n ≤ s) (S : Finset (↥A)) (size : S.card < n) (x : ↥A) :
    (D.marked cap).Has S x ↔ (E.marked cap).Has (S.image w.sub) (w.sub x) := by
  rw [Stable.marked,Stable.marked,D.has_iff cap size,E.has_iff cap (card_image_le.trans_lt size),
    w.sub_image,w.sub_apply]
  exact h.at_entry _ _

theorem rank (cap : n ≤ s) (S : Finset (↥A)) (size : S.card ≤ n) :
    (D.marked cap).r S = (E.marked cap).r (S.image w.sub) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx] at size
    have small : S.card < n := size
    have e := ih small.le
    rw [image_insert]
    have eq := test h cap S small x
    by_cases zero : (D.marked cap).Has S x
    · exact zero.trans (e.trans (eq.mp zero).symm)
    rw [gain zero,gain (mt eq.mpr zero),e]

def ambient (h : w.Related D.F E.F) : D.ambient.Rename E.ambient where
  e := w.sub
  rank := rank_determined w.sub (D.restricted _ _).trunc (E.restricted _ _).trunc
    (rank h _)

end QIso.Geometry.Marked

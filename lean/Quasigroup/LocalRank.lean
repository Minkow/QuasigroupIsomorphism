import Quasigroup.ClosureRank

/-! Consistent local ranks induce a genuine truncated rank. The local
realizations need agree only on numerical ranks of their restrictions.
No identification of their different ambient spaces is needed. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Geometry
open Finset
universe u
variable {A : Type u} [DecidableEq A] {n : ℕ}

def LocalRank (n : ℕ) (w : Finset A → ℕ) :=
  ∀ S : Finset A, S.card ≤ n+1 → ∃ R : Rank A, ∀ T ⊆ S, R.r T = w T

namespace LocalRank
variable {w : Finset A → ℕ} (h : LocalRank n w)

def closure (h : LocalRank n w) : ShortClosure A n where
  cl S := {a | w (insert a S) = w S}
  mem := by
    intro S _ a ha
    exact congrArg w (insert_eq_of_mem ha)
  up := by
    intro S T size le x eq
    obtain ⟨R,agree⟩ := h (insert x T) ((card_insert_le _ _).trans (Nat.succ_le_succ size))
    have d : R.Has S x := by
      rw [Rank.Has,agree _ (insert_subset_insert _ le),agree _ (le.trans (subset_insert _ _))]
      exact eq
    change w (insert x T) = w T
    rw [← agree _ (Subset.refl _),← agree _ (subset_insert _ _)]
    exact d.up le
  fix := by
    intro S size a dep
    ext x
    have l : (insert x (insert a S)).card ≤ n+1 := (card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans size))
    obtain ⟨R,e⟩ := h _ l
    have sub : S ⊆ insert x (insert a S) := (subset_insert _ _).trans (subset_insert _ _)
    have d : R.Has S a := by
      rw [Rank.Has,e _ (subset_insert _ _),e _ sub]
      exact dep
    change w (insert x (insert a S)) = w (insert a S) ↔ w (insert x S) = w S
    rw [← e _ (Subset.refl _),← e _ (subset_insert _ _),
      ← e _ (insert_subset_insert x (subset_insert a S)),← e _ sub,insert_comm,
      show R.r (insert a (insert x S)) = R.r (insert x S) from d.up (subset_insert _ _),
      show R.r (insert a S) = R.r S from d]
  swap := by
    intro S size a b yes no
    have l : (insert b (insert a S)).card ≤ n+1 := (card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans size))
    obtain ⟨R,e⟩ := h _ l
    have q : insert b S ⊆ insert b (insert a S) := insert_subset_insert b (subset_insert a S)
    have d : R.Has (insert a S) b := by
      rw [Rank.Has,e _ (Subset.refl _),e _ (subset_insert _ _)]
      exact yes
    have u : ¬ R.Has S b := by
      rw [Rank.Has,e _ q,e _ ((subset_insert _ _).trans q)]
      exact no
    change w (insert a (insert b S)) = w (insert b S)
    rw [← e _ q,insert_comm,← e _ (Subset.refl _),insert_comm]
    exact d.exchange u

include h in
theorem realizes {S : Finset A} (small : S.card ≤ n) : h.closure.rank.r S = w S := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨R,agree⟩ := h ∅ (by simp)
    rw [← agree _ (Subset.refl _),Rank.empty,Rank.empty]
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx] at small
    have old := ih ((Nat.le_succ _).trans small)
    have step : h.closure.rank.r (insert x S) = h.closure.rank.r S ↔
        w (insert x S) = w S := h.closure.rank_has small
    obtain ⟨R,agree⟩ := h (insert x S) (by rw [card_insert_of_notMem hx]; omega)
    have low := R.mono (subset_insert x S)
    have high := R.one_more S x
    rw [agree _ (subset_insert _ _),agree _ (Subset.refl _)] at low high
    have lo := h.closure.rank.mono (subset_insert x S)
    have hi := h.closure.rank.one_more S x
    omega

include h in
theorem truncate : ∃ R : Rank A,
    (∀ S, R.r S ≤ n) ∧ ∀ S : Finset A, S.card ≤ n → R.r S = w S :=
  ⟨h.closure.rank,h.closure.trunc,fun _ e => h.realizes e⟩

end LocalRank
end QIso.Geometry

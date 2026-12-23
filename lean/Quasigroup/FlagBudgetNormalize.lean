import Quasigroup.FlagBudgetDepth

/-! A non-normal list admits a concrete next edit. Its index is always within one original flag. Blocks separated by an original boundary are never joined. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagBudget
universe u v w
variable {τ x y z t c : ℝ} {a b d k n : ℕ}
open Piece
variable {L M : Row} {D E : Board}

inductive Pending (τ : ℝ) (D : Board) : Prop
  | finish (P Q : Board) (l r : Row) (m : Mass) (h : m.val < 20*τ)
      (src : D = P ++ [l ++ [live m] ++ r] ++ Q) : Pending τ D
  | combine (P Q : Board) (l r : Row) (m n : Mass) (h : m.val+n.val ≤ 2*τ)
      (src : D = P ++ [l ++ [locked m,locked n] ++ r] ++ Q) : Pending τ D

theorem pending (h : ¬Normal τ D) : Pending τ D := by
  unfold Normal at h
  push Not at h
  obtain ⟨L,t,a⟩ := h
  obtain ⟨P,Q,e⟩ := List.append_of_mem t
  by_cases g : ∀ m, live m ∈ L → 20*τ ≤ m.val
  · have b : ¬∀ l r x y, L = l ++ [locked x,locked y] ++ r → 2*τ < x.val+y.val :=
      fun j => a ⟨g,j⟩
    push Not at b
    obtain ⟨l,r,x,y,v,m⟩ := b
    exact .combine P Q l r x y m (by simp [e,v])
  push Not at g
  obtain ⟨m,j,h⟩ := g
  obtain ⟨l,r,v⟩ := List.append_of_mem j
  exact .finish P Q l r m h (by simp [e,v])

theorem Pending.next (h : Pending τ D) : ∃ E t, Move τ D E t := by
  cases h with
  | finish P Q l r m h e =>
    exact ⟨_,_,P,Q,l,r,_,_,.finish m h.le,e,rfl⟩
  | combine P Q l r m n h e =>
    exact ⟨_,_,P,Q,l,r,_,_,.combine m n h,e,rfl⟩

end QIso.FlagBudget


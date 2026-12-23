import Quasigroup.LayerRun

/-! Count projections, restarts, both split children and early exits.
A full homogeneous tree dominates even a failed comparison. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active Factors
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a : ℕ} {b : V.Names → ℝ}

theorem Tree.positive {K : V.Names → Type u} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {A : V.Groups a K} {n : ℕ} (t : Tree A n) : 0 < n := by
  cases t <;> omega

namespace Call
variable {C : Call V a b O} {phase : Bool} {n : ℕ} {w : Reply C.H}

theorem Run.dominated (h : C.Run phase n w) :
    ∃ k, Tree C.A k ∧ n + (if phase then 1 else 0) ≤ 2*k := by
  induction h with
  | @noBase C _ =>
    obtain ⟨k,t⟩ := stratify C.A C.keep
    exact ⟨k,t,by have := t.positive; simp; omega⟩
  | project _ _ ih =>
    obtain ⟨k,t,hk⟩ := ih
    exact ⟨k,t,by simpa using hk⟩
  | @unit C m e _ _ => exact ⟨_,.trivial C.keep e,by simp⟩
  | @leaf C m pos full leaf _ _ => exact ⟨_,.leaf C.keep pos full leaf,by simp⟩
  | @noUnary C _ _ _ _ =>
    obtain ⟨k,t⟩ := stratify C.A C.keep
    exact ⟨k,t,by have := t.positive; simp; omega⟩
  | @unary C _ pos bad p _ _ _ ih =>
    obtain ⟨k,t,hk⟩ := ih
    exact ⟨_,.shrink C.keep pos bad t,by simp at hk ⊢; omega⟩
  | @noTop C s pos proper _ _ ih =>
    obtain ⟨k,t,hk⟩ := ih
    obtain ⟨l,r⟩ := stratify (C.A.region (incl C.K))
      (C.keep.restrict _ (fun _ => Subtype.val_injective))
    exact ⟨_,.branch C.keep pos s.full proper t r,by simp at hk ⊢; omega⟩
  | @both C s pos proper _ _ _ _ _ _ _ _ left right =>
    obtain ⟨k,t,hk⟩ := left
    obtain ⟨l,r,hl⟩ := right
    exact ⟨_,.branch C.keep pos s.full proper t r,by simp at hk hl ⊢; omega⟩

theorem Run.count (h : C.Run phase n w) :
    n ≤ 2 + 6 * Nat.log2 C.activeSize := by
  obtain ⟨k,t,hk⟩ := h.dominated
  unfold activeSize
  rcases t.cost with ⟨_,rfl⟩|cost
  · omega
  have q := Nat.lt_log2_self (n := size C.K)
  have h := lt_of_le_of_lt cost (Nat.pow_lt_pow_left q (show 3 ≠ 0 by decide))
  rw [← pow_mul] at h
  have le := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp h
  omega

end Call
end QIso.Glue.Family

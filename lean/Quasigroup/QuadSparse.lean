import Quasigroup.QuadPairs
import Quasigroup.ShortList

/-! Any finite list of generators either fits in k slots after compression or already generates at least two to the k elements on some k entries. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]
namespace Predictor
variable {X : Type u} [AddCommGroup X] {Γ : Set X} {k : ℕ}

theorem doubles [Finite X] {U V : AddSubgroup X} (h : U < V) :
    2*Nat.card U ≤ Nat.card V := by
  exact Short.doubles (H := U.toSubgroup) (K := V.toSubgroup) h

def entry (Γ : Set X) : Option Γ → X
  | none => 0
  | some z => z.val

def span (a : Fin k → Option Γ) :=
  AddSubgroup.closure (Set.range (entry Γ ∘ a))

theorem sub (a : Fin k → Option Γ) : span a ≤ AddSubgroup.closure Γ := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  rw [Function.comp_apply]
  cases a i with
  | none => exact AddSubgroup.zero_mem _
  | some w => exact AddSubgroup.subset_closure w.property

theorem grow (a : Fin k → Option Γ) (e : span a ≠ AddSubgroup.closure Γ) :
    ∃ b : Fin (k+1) → Option Γ, span a < span b := by
  have u : ¬Γ ⊆ (↑(span a) : Set X) := fun v =>
    e (le_antisymm (sub a) ((AddSubgroup.closure_le _).mpr v))
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp u
  let b : Fin (k+1) → Option Γ := Fin.cons (some ⟨x,hx⟩) a
  refine ⟨b,lt_of_le_not_ge (AddSubgroup.closure_mono ?_) (fun v => nx (v ?_))⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,by simp [b]⟩
  exact AddSubgroup.subset_closure ⟨0,by simp [b,entry]⟩

theorem small_set [Finite X] (Γ : Set X) (k : ℕ) :
    ∃ a : Fin k → Option Γ, span a = AddSubgroup.closure Γ ∨ 2^k ≤ Nat.card (span a) := by
  induction k with
  | zero => exact ⟨fun _ => none,Or.inr Nat.card_pos⟩
  | succ k ih =>
    obtain ⟨a,h⟩ := ih
    by_cases e : span a = AddSubgroup.closure Γ
    · let b : Fin (k+1) → Option Γ := Fin.cons none a
      refine ⟨b,Or.inl (le_antisymm (sub _) ?_)⟩
      rw [← e]
      apply AddSubgroup.closure_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨i.succ,by simp [b]⟩
    obtain ⟨b,v⟩ := grow a e
    exact ⟨b,Or.inr (by rw [pow_succ']; exact
      (Nat.mul_le_mul_left _ (h.resolve_left e)).trans (doubles v))⟩

end Predictor

end QIso.Fourier


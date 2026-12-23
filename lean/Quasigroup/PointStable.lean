import Quasigroup.PointRound

/-! Each nonstationary round gains a class, so the partition after
the table order many rounds has the required witness property. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset
universe u v w t a b c
variable {α : Type u} {β : Type v} {γ : Type w} {ι : Type t} {κ : Type a}
    {P : Table α} {Q : Table β} {R : Table γ}

variable {S : Set α} {E F : Setoid α}

def Permanent (S : Set α) (E : Setoid α) := ∀ x ∈ S, ∀ y, E x y ↔ y ∈ S

theorem Permanent.step (r : Permanent S E) (P : Table α) : Permanent S (refine P S E) := by
  intro x hx y
  rw [refine,Setoid.inf_iff_and,r _ hx,Setoid.ker_def]
  exact and_iff_left_of_imp (fun hy => by ext; simp [observe,hx,hy])

theorem Permanent.round (r : Permanent S E) (P : Table α) (j : ℕ) :
    Permanent S (atRound P S E j) := by
  induction j with
  | zero => exact r
  | succ j ih => rw [Glue.step]; exact ih.step P

variable [Fintype α]

theorem increase (h : E ≤ F) (ne : E ≠ F) :
    Fintype.card (Quotient F) < Fintype.card (Quotient E) := by
  let p : Quotient E → Quotient F := Quotient.map id (fun _ _ v => h v)
  apply Fintype.card_lt_of_surjective_not_injective p
  · intro x
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
    exact ⟨Quotient.mk E a,rfl⟩
  intro e
  apply ne
  refine le_antisymm h (fun a b q => Quotient.exact
    (e (a₁ := Quotient.mk E a) (a₂ := Quotient.mk E b) ?_))
  exact Quotient.sound (s := F) q

def final (P : Table α) (S : Set α) (E : Setoid α) := atRound P S E (Fintype.card α)

theorem stationary (P : Table α) (S : Set α) (E : Setoid α) :
    refine P S (final P S E) = final P S E := by
  have stay (i : ℕ) (h : refine P S (atRound P S E i) = atRound P S E i)
      (j : ℕ) (le : i ≤ j) : refine P S (atRound P S E j) = atRound P S E j := by
    induction le with
    | refl => exact h
    | step _ ih => rw [step,ih]; exact ih
  by_contra failure
  have growth (j : ℕ) (le : j ≤ Fintype.card α+1) :
      j ≤ Fintype.card (Quotient (atRound P S E j)) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      rw [step]
      exact (ih (by omega)).trans_lt (increase inf_le_left
        (fun h => failure (stay j h _ (by omega))))
  have lo := growth _ le_rfl
  have hi := Fintype.card_le_of_surjective
    (Quotient.mk (atRound P S E (Fintype.card α+1))) Quotient.mk_surjective
  omega

theorem final_regular (P : Table α) (S : Set α) (E : Setoid α) : Regular P S (final P S E) :=
  regular (stationary P S E)

end QIso.Glue

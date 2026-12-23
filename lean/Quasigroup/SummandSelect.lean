import Quasigroup.SummandLetters

/-! For the existence argument, choose any first letter. The search can also select the earliest such letter in a supplied enumeration without assuming that this order transports. -/
set_option autoImplicit false
namespace QIso.Summands
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) (S : Finset X) (L : List X) {W l d p s r k j : ℕ}
open Returns
variable {D : ℝ} {m : ℕ} {C E : Finset Y} {e : X ≃+ Y}
  (a : carries e.toEquiv A C) (b : carries e.toEquiv B E)
variable (xs : List X) (all : ∀ x, x ∈ xs)

def select (x : X) :=
  (xs.find? (fun y => decide (y ∈ options A B K L x))).getD 0

include all in
theorem selection (x : X) (u : x ∈ plus (rareSum A B K) (sums L)) :
    select A B K L xs x ∈ options A B K L x := by
  unfold select
  cases h : xs.find? (fun y => decide (y ∈ options A B K L x)) with
  | some a =>
    have v := List.find?_some h
    exact of_decide_eq_true v
  | none =>
    obtain ⟨y,v⟩ := exists_letter A B K L u
    exact (List.find?_eq_none.mp h y (all y) (decide_eq_true v)).elim

def flat (r : ℕ) : Fin (r^2) ≃ (Fin r × Fin r) :=
  (finCongr (pow_two r)).trans finProdFinEquiv.symm

def addresses (w : Board (Fin r) X) (i : Fin (r^2)) := atCell w (flat r i)

def chosen (w : Board (Fin r) X) (i : Fin (r^2)) :=
  select A B K L xs (addresses w i)

def Allowed (w : Board (Fin r) X) (x : Fin (r^2) → X) :=
  ∀ i, x i ∈ options A B K L (addresses w i)

def boardMap (e : X ≃+ Y) (w : Board (Fin r) X) : Board (Fin r) Y :=
  (e ∘ w.1,e ∘ w.2)

include a b in
theorem used {w : Board (Fin r) X} {x : Fin (r^2) → X}
    (h : Allowed A B K L w x) :
    Allowed C E K (L.map e) (boardMap e w) (e ∘ x) := by
  intro i
  have t : addresses (boardMap e w) i = e (addresses w i) := (map_add e _ _).symm
  rw [t]
  exact letters_move A B K L a b _ (h i)

end QIso.Summands


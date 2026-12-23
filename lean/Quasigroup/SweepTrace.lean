import Quasigroup.SweepInheritance
import Quasigroup.SweepOneRoot

/-! An instrumented computation records every requested point or pair comparison, even if its current coset is empty. The input group of each such comparison is retained for checking. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}
variable {J : Type t} [Group J] {n : ℕ}

inductive Call (α : Type u)
  | equality {A B : Set α} (D : Run (Perm α) A B) (P Q : Table α)
  | colors {A B : Set α} (D : Run (Perm α) A B) (a : Ink α)

namespace Call

def input : Call α → State (Perm α)
  | .equality D _ _ => D.out
  | .colors D _ => D.out

def positions : Call α → Type u
  | @equality _ A _ _ _ _ => Letter A × Letter A
  | @colors _ A _ _ _ => ↥A

def target : Call α → Type u
  | @equality _ _ B _ _ _ => Letter B × Letter B
  | @colors _ _ B _ _ => ↥B

theorem small (A : Set α) (h : Fintype.card α ≤ n) : Nat.card ↥A ≤ n := by
  simpa only [Nat.card_eq_fintype_card] using
    (Fintype.card_le_of_injective (Subtype.val : ↥A → α) Subtype.val_injective).trans h

theorem pair (A : Set α) (h : Fintype.card α ≤ n) :
    Nat.card (Letter A × Letter A) ≤ (n+n^2)^2 := by
  have p := small A h
  simp only [Letter,Nat.card_prod,Nat.card_sum,pow_two]
  exact Nat.mul_le_mul (Nat.add_le_add p (Nat.mul_le_mul p p)) (Nat.add_le_add p (Nat.mul_le_mul p p))

theorem size (z : Call α) (h : Fintype.card α ≤ n) :
    Nat.card z.positions ≤ (n+n^2)^2 ∧ Nat.card z.target ≤ (n+n^2)^2 := by
  cases z with
  | equality => exact ⟨pair _ h,pair _ h⟩
  | colors =>
    have r : n ≤ (n+n^2)^2 := by nlinarith
    exact ⟨(small _ h).trans r,(small _ h).trans r⟩

end Call

structure Trace (α : Type u) (X : Type v) where
  value : X
  tries : ℕ
  log : List (Call α)

def Trace.map (f : X → Y) (r : Trace α X) : Trace α Y := ⟨f r.value,r.tries,r.log⟩

end QIso.Sweep


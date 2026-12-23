import Quasigroup.NumberSource
import Quasigroup.NumberWords

/-! A source scan whose stopping time depends only on the number of admitted maps. The same tuple supplies both types of point exit and the basis case. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {K : Type w} [Field K] [Module K Y] {r n R : ℕ}
  {B : Fin n → X →+ Y} {L : X →+ Y}
attribute [local instance] Interpolate.homEq
variable [Fintype X] [DecidableEq Y] [Fintype K]
  {A : List (X →+ Y)} {ks : List K}

inductive Reply (X : Type u) (Y : Type v) (K : Type w) [AddCommGroup X] [AddCommGroup Y] where
  | low (m : ℕ) (F : Fin m → X →+ Y) (c : Fin m → K)
  | full (m : ℕ) (F : Fin m → X →+ Y)
  | basis (m : ℕ) (F : Fin m → X →+ Y)

def climb (ks : List K) (A : List (X →+ Y)) (R : ℕ) :
    ℕ → (n : ℕ) → (Fin n → X →+ Y) → Reply X Y K
  | 0,n,B => .full n B
  | fuel+1,n,B =>
    match A.find? (outside K B) with
    | none => .basis n B
    | some L =>
      match (words ks n).find? (close R B L) with
      | some v => .low (n+1) (Fin.cons L B) (Fin.cons 1 (-v))
      | none => climb ks A R fuel (n+1) (Fin.cons L B)

def scan (ks : List K) (A : List (X →+ Y)) (r R : ℕ) :=
  climb ks A R r 0 Fin.elim0

def Correct (A : List (X →+ Y)) (r R : ℕ) : Reply X Y K → Prop
  | .low m F c =>
    0 < m ∧ m ≤ r ∧ (∀ i, F i ∈ A) ∧ combo K F c ≠ 0 ∧ volume (combo K F c) ≤ R
  | .full m F => m = r ∧ (∀ i, F i ∈ A) ∧ Strong K F R
  | .basis m F => m < r ∧ (∀ i, F i ∈ A) ∧ Strong K F R ∧ ∀ L ∈ A, ∃ v, L = combo K F v

omit [Fintype K] in
theorem extend_tuple (enough : ∀ k, k ∈ ks) (h : Strong K B R)
    (e : (words ks n).find? (close R B L) = none) :
    Strong K (Fin.cons L B) R := by
  apply augment h
  intro v
  exact lt_of_not_ge fun j => List.find?_eq_none.mp e v (all_words enough v) ((nearby v).mpr j)

end QIso.Numbering


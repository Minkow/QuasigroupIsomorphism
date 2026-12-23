import Quasigroup.NumberResult
import Quasigroup.NumberCodes

/-! A single source execution supplies candidates for every compatible target. The order of the target list is unrestricted. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {U : Type w} [AddCommGroup U] {V : Type t} [AddCommGroup V]
  {p : ℕ} [Fact (Nat.Prime p)] [Module (ZMod p) Y] [Module (ZMod p) V]
  {r n R : ℕ} (a : X ≃+ U) (b : Y ≃+ V) {B : Fin n → X →+ Y}
  {A : List (X →+ Y)} {S : Finset (U →+ V)}
attribute [local instance] Interpolate.homEq
variable [Fintype X] [Fintype U] [DecidableEq Y] [DecidableEq V]
variable {xs : List X} {ks : List (ZMod p)}

def Covers (xs : List X) (A : List (X →+ Y)) (S : Finset (U →+ V))
    (r R : ℕ) : Reply X Y (ZMod p) → Prop
  | .low m F c =>
      0 < m ∧ m ≤ r ∧ (store S c R).card ≤ S.card^m*R ∧
      ∃ x, xs.find? (nonzero (mix F c)) = some x ∧
        combo (ZMod p) F c x ≠ 0 ∧
        ∀ (a : X ≃+ U) (b : Y ≃+ V), Corresponds a b A S →
          b (combo (ZMod p) F c x) ∈ store S c R
  | .full m F =>
      m = r ∧ (candidates (ZMod p) S m).card ≤ Fintype.card U*S.card^m ∧
      ∃ x, xs.find? (freeAt (ZMod p) F) = some x ∧
        LinearIndependent (ZMod p) (evals F x) ∧
        ∀ (a : X ≃+ U) (b : Y ≃+ V), Corresponds a b A S →
          b ∘ evals F x ∈ candidates (ZMod p) S m
  | .basis m F =>
      m < r ∧ Function.Injective (combo (ZMod p) F) ∧
      (bases (ZMod p) R S m).card ≤ S.card^m ∧
      ∀ (a : X ≃+ U) (b : Y ≃+ V), Corresponds a b A S →
        move a b F ∈ bases (ZMod p) R S m

theorem verified {q : Reply X Y (ZMod p)} (h : Correct A r R q) (S : Finset (U →+ V))
    (full : ∀ x, x ∈ xs) (one : 1 ≤ R) (space : p^r ≤ R+1) : Covers xs A S r R q := by
  cases q with
  | low m F c =>
    obtain ⟨pos,size,mem,ne,small⟩ := h
    obtain ⟨x,hx,g⟩ := witness full ne
    exact ⟨pos,size,store_bound _ _ _,x,hx,g,fun e d v => low_goal e d v mem small g⟩
  | full m F =>
    obtain ⟨rfl,mem,hard⟩ := h
    obtain ⟨x,hx,g⟩ := locate hard (by rwa [ZMod.card]) full
    exact ⟨rfl,amount _ _,x,hx,g,fun e d v => long_goal e d v mem g⟩
  | basis m F =>
    obtain ⟨size,mem,hard,span⟩ := h
    exact ⟨size,inject hard one,bases_count _ _ _,fun e d v => basis_goal e d v mem hard span⟩

theorem result (enough : ∀ k, k ∈ ks) (full : ∀ x, x ∈ xs) (A : List (X →+ Y))
    (one : 1 ≤ R) (space : p^r ≤ R+1) :
    let q := scan ks A r R
    Correct A r R q ∧ ∀ S : Finset (U →+ V), Covers xs A S r R q :=
  ⟨scan_ok enough A r R,fun S => verified (scan_ok enough A r R) S full one space⟩

end QIso.Numbering


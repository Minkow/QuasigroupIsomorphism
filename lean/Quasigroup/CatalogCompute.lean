import Quasigroup.CatalogChoices
import Quasigroup.CatalogScan

/-! An executable version of short-basis interpolation. The coefficient lookup uses the given order. A failed lookup has the same zero default as the mathematical decoder. -/
set_option autoImplicit false
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
open Numbering Numbering.Paper Cluster
open Shared (result)
variable {X : Type s} [AddCommGroup X] {Y : Type t} [AddCommGroup Y]
  {U : Type a} [AddCommGroup U] {V : Type b} [AddCommGroup V]
  (a : Ω → X ≃+ U) (b : Ω → Y ≃+ V)
  {p d T : ℕ} {η : ℝ}
  {F : Fin n → X →+ Y} {L : X →+ Y}
variable [Fact p.Prime] [Module (ZMod p) Y] [Module (ZMod p) V]
    [Fintype X] [DecidableEq Y]
    {M : List (X →+ Y)} {ks : List (ZMod p)} {R : ℕ}
attribute [local instance] Interpolate.homEq

def rebuild (ks : List (ZMod p)) (F : Fin n → X →+ Y) (y : Fin n → U →+ V)
    (L : X →+ Y) : U →+ V :=
  match (words ks n).find? (fun v => decide (L = mix F v)) with
  | some w => mix y w
  | none => 0

theorem rebuild_eq (h : ∀ x, x ∈ ks) (u : Strong (ZMod p) F R) (z : 1 ≤ R)
    (y : Fin n → U →+ V) : rebuild ks F y = recombine p F y := by
  funext L
  unfold rebuild recombine
  cases eq : (words ks n).find? (fun v => decide (L = mix F v)) with
  | none =>
    cases a : pick univ (fun v => L = combo (ZMod p) F v) with
    | none => rfl
    | some w =>
      have b := List.find?_eq_none.mp eq w (all_words h w)
      simp only [decide_eq_true_eq,mix_eq,(picked a).2,not_true_eq_false] at b
  | some v =>
    have b : L = combo (ZMod p) F v := by
      simpa only [decide_eq_true_eq,mix_eq] using List.find?_some eq
    have o := Numbering.inject u z
    rw [found (P := fun v => L = combo (ZMod p) F v) (mem_univ v) b
      (fun _ _ c => o (c.symm.trans b))]
    exact mix_eq y v

def replay (ks : List (ZMod p)) (M : List (X →+ Y)) (r R : ℕ)
    (offer : (X →+ Y) → List (U →+ V)) : Option (List ((X →+ Y) → U →+ V)) :=
  match scan ks M r R with
  | .basis n F => some ((choices n (fun i => offer (F i))).map (rebuild ks F))
  | _ => none

end QIso.Catalog


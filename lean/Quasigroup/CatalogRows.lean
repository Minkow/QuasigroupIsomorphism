import Quasigroup.CatalogReplay

/-! Cache the coefficient vector for each source matrix once, before trying target tuples. The returned rows include repeated requests in their original order. -/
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

def coefficients (ks : List (ZMod p)) (F : Fin n → X →+ Y) (L : X →+ Y) :=
  (words ks n).find? (fun v => decide (L = mix F v))

def fill (y : Fin n → U →+ V) : Option (Fin n → ZMod p) → (U →+ V)
  | none => 0
  | some w => mix y w

def matrixRows (ks : List (ZMod p)) (M : List (X →+ Y)) (r R : ℕ)
    (offer : (X →+ Y) → List (U →+ V)) : Option (List (List (U →+ V))) :=
  match scan ks M r R with
  | .basis n F =>
    let rows := M.map (coefficients ks F)
    some ((choices n (fun i => offer (F i))).map fun y => rows.map (fill y))
  | _ => none

theorem matrixRows_eq (offer : (X →+ Y) → List (U →+ V)) :
    matrixRows ks M r R offer = (replay ks M r R offer).map fun L =>
      L.map (fun f => M.map f) := by
  unfold matrixRows replay
  cases scan ks M r R with
  | low _ _ _ | full _ _ => rfl
  | basis n F =>
    simp only [Option.map_some,List.map_map]
    apply congrArg some
    apply congrArg (fun f => List.map f _)
    funext y
    apply congrArg (fun f => List.map f M)
    funext L
    simp only [Function.comp_apply,coefficients,rebuild]
    cases (words ks n).find? (fun v => decide (L = mix F v)) <;> rfl

end QIso.Catalog


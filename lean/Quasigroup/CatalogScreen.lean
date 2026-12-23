import Quasigroup.CatalogRun

/-! Reject a failed decode, an incorrect size or an incorrect color table. The screen by itself does not claim to recognize a transport. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
open Fourier Plot Restriction
open scoped Forecast Panel
variable {p d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}

theorem unchanged (A : Formula Z s) (e : Move s t) :
    (A.push e).nodes = A.nodes ∧ (A.push e).cost = A.cost := by
  induction A generalizing t with
  | constant => cases e; exact ⟨rfl,rfl⟩
  | branch K g U ih =>
    cases e with
    | cons b e =>
      simp only [Formula.push,Formula.cost,Formula.nodes,Key.push]
      exact ⟨congrArg (1+·) (sum_congr rfl fun i _ => (ih i _).1),
        congrArg (_ + ·) (sum_congr rfl fun i _ => (ih i _).2)⟩

def Pass (A : Formula Z s) (y : Cell t → Z) (B : Formula Z t) :=
  B.nodes = A.nodes ∧ B.cost = A.cost ∧ B.evaluate = y

theorem passed {A : Formula Z s} (h : A.Valid F) (e : Move s t) (y : Cell t → Z) :
    Pass A y (A.push e) ↔ ∀ x, y (e.act x) = F x :=
  (and_iff_right (unchanged A e).1).trans
    ((and_iff_right (unchanged A e).2).trans (Formula.check_exact h e y))

def screen (A : Formula Z s) (y : Cell t → Z) (L : List (Formula Z t)) :=
  L.filter fun B => decide (Pass A y B)

theorem screened {A : Formula Z s} {y : Cell t → Z} {B : Formula Z t}
    {L : List (Formula Z t)} : B ∈ screen A y L ↔ B ∈ L ∧ Pass A y B := by
  simp [screen]

theorem exact {A : Formula Z s} (h : A.Valid F)
    {y : Cell t → Z} {L : List (Formula Z t)} (e : Move s t)
    (u : (∀ x, y (e.act x) = F x) → A.push e ∈ L) :
    A.push e ∈ screen A y L ↔ ∀ x, y (e.act x) = F x := by
  rw [screened,passed h]
  exact and_iff_right_of_imp u

end QIso.Catalog


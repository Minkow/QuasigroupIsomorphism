import Quasigroup.PlotChart

/-! A shape has one list of centers for each prefix. The construction below forms a single residual relation, independent of how many graphs are listed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}

def fibers (P : Cell (B::s) → Prop) (x : Cell s) :=
  univ.filter fun y : B.V => P (join x y)

theorem fiber (P : Cell (B::s) → Prop) (x : Cell s) (y : B.V) :
    y ∈ fibers P x ↔ P (join x y) := by simp [fibers]

def residual (P : Cell (B::s) → Prop) (M : Finset (Cell s →+ B.V)) :=
  Sparse.pending (fibers P) M

theorem incidence (P : Cell (B::s) → Prop) (M : Finset (Cell s →+ B.V)) (x : Cell s) :
    residual P M x ↔ ∃ y, P (join x y) ∧ ∀ L ∈ M, L x ≠ y := by
  simp only [residual,Sparse.pending,fiber]

theorem fraction (P : Cell (B::s) → Prop) :
    density (Sparse.raw (fibers P)) = density P :=
  mean_equiv (along s B).symm _ _ fun ⟨x,y⟩ => by
    change tag (y ∈ fibers P x) = tag (P (join x y))
    rw [fiber]

inductive Plan : Shape.{u} → Type (u+1) where
  | empty : Plan []
  | step {s : Shape.{u}} {B : Block.{u}} :
    Finset (Cell s →+ B.V) → Plan s → Plan (B::s)

namespace Plan

def names : {s : Shape.{u}} → Plan s → List (Chart s)
  | _, empty => []
  | _, step M p => M.toList.map Chart.last ++ p.names.map Chart.old

def amount : {s : Shape.{u}} → Plan s → ℕ
  | _, empty => 0
  | _, step M p => M.card + p.amount

theorem length (p : Plan s) : p.names.length = p.amount := by
  induction p with
  | empty => rfl
  | step M p ih => simp [names,amount,ih]

def finalSet : {s : Shape.{u}} → Plan s → (Cell s → Prop) → Cell [] → Prop
  | _, empty, P => P
  | _, step M p, P => p.finalSet (residual P M)

def Covers (p : Plan s) (P : Cell s → Prop) :=
  ∀ x, P x → ∃ g ∈ p.names, g.hit x

end Plan

end QIso.Plot


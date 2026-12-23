import Quasigroup.CoupledDirect
import Quasigroup.AdaptiveRows

/-! Two independent markers distinguish forbidden tuple entries
from positions outside the current orbit. Only the first marker
is introduced by the pullback. -/
set_option autoImplicit false
namespace QIso.Coupled
open Short Schreier Glue
universe u v w z r t
variable {G : Type u} [Group G] {F : Type v} [Group F] {C : Type w} [Group C]
  {Y : Type z} [MulAction G Y] [MulAction F Y] [MulAction C Y]
  {A : Type r}

variable {D : Y → Type t} [∀ y, MulAction C (D y)]
  [∀ y, DecidableEq (D y)] [∀ y, Fintype (D y)]

abbrev Arrays (D : Y → Type t) (A : Type r) := ∀ y, D y → Option (Option A)

abbrev Tables (C : Type w) (D : Y → Type t) (A : Type r) :=
  List C → Arrays D A → Arrays D A → State C

def TableCorrect (tables : Tables C D A) :=
  ∀ T a b, (reply (tables T a b)).Correct
    (fun g => g ∈ groupOf T ∧ ∀ y v, a y v = b y (g • v))

variable (π : G →* C) (raise : List G → Sims.Lifter G C)
    (witness : ∀ y, D y) (tables : Tables C D A)

def usingRows : Methods G C Y A where
  sectionAt := raise
  colors T c e := tables T (Position.rows T witness c) (Position.rows T witness e)

omit [MulAction G Y] in
theorem row_methods (lift : ∀ S, Sims.Exact (raise S) π S)
    (support : ∀ (T : List C) y, Position.Supports T y (witness y))
    (solve : TableCorrect tables) :
    Valid (usingRows raise witness tables) π := by
  refine ⟨lift,fun T c e => ?_⟩
  exact (Position.rows_reply T witness (support T) c e (fun g => g ∈ groupOf T)
    (fun _ h => h) _).mp (solve T _ _)

variable [DecidableEq Y] [Fintype Y] (d : Data G F C Y)
    (member : G → List G → Bool) (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (L : List Y) (all : ∀ y, y ∈ L)
include ok all

theorem reduction (lift : ∀ S, Sims.Exact (raise S) d.right S)
    (support : ∀ (T : List C) y, Position.Supports T y (witness y)) (solve : TableCorrect tables)
    (r : G) (S : List G) (c e : Y → A) :
    (reply (d.run (usingRows raise witness tables) r S c e member L).state).Correct
      (fun g => g ∈ coset r (groupOf S) ∧ ∀ y, c y = e (g • y)) :=
  d.correct _ all (row_methods d.right raise witness tables lift support solve) ok r S c e

end QIso.Coupled

import Quasigroup.SweepStore

/-! Replacing every intermediate action by its table on the new points preserves the whole comparison, including empty answers. -/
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
namespace Run
variable (D : Run (Perm α) A B)
variable (P Q : Table α) (m : Perm α → List (Perm α) → Bool)
  (ok : ∀ g A, m g A = true ↔ g ∈ groupOf A)

def build : (i : ℕ) → Run (Perm α) (layer P A i) (layer Q B i)
  | 0 => D
  | i+1 => ((build i).step P Q m ok).reset

theorem build_iff (f : Perm α) (i : ℕ) :
    (D.build P Q m ok i).Reads f ↔ (D.iterate P Q m ok i).Reads f := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih => rw [build,iterate,reset_iff,step_iff,step_iff,ih]

def expanded : Run (Perm α) (P.gen A) (Q.gen B) :=
  (D.build P Q m ok (Nat.card α+1)).changeSets (stationary _ _ (Nat.le_succ _))
    (stationary _ _ (Nat.le_succ _))

theorem expanded_iff (f : Perm α) :
    (D.expanded P Q m ok).Reads f ↔ D.Reads f ∧ Product P Q (P.gen A) f := by
  rw [expanded,reads_change,build_iff,← full_iff _ _ _ m ok,full,reads_change]

end Run

end QIso.Sweep


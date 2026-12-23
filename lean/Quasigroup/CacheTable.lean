import Quasigroup.SiftCost
import Quasigroup.StateImage

/-! Incremental compression in a faithful representation. Keep the previously completed table. Extend it only when a generator enlarges the subgroup. -/
set_option autoImplicit false
namespace QIso.Sims.Cache
open Short Schreier
universe u v w
variable {A : Type u} [Group A] {G : Type v} [Group G] {X : Type w}
  [MulAction G X] [DecidableEq X] (U : List X) (b : ℕ) (f : A →* G)

abbrev Record (A : Type u) (G : Type v) := List A × List G

def add (g : A) (s : Record A G) : Record A G :=
  if (sift U s.2 (f g)).isNone then s
  else (g::s.1,completeTable U ((g::s.1).map f) (U.length*b) s.2)

def build : List A → Record A G
  | [] => ([],[])
  | g::L => add U b f g (build L)

def Good (s : Record A G) : Prop :=
  groupOf s.2 = groupOf (s.1.map f) ∧ Closed U s.2 ∧ s.2.length ≤ score U s.2

theorem empty : Good U f ([],[]) := by
  refine ⟨rfl,?_,Nat.zero_le _⟩
  intro x h
  cases (show x ∈ ([] : List G) from h)

theorem height {S T : List G} (k : ℕ) (h : groupOf T ≤ groupOf S)
    (small : T.length ≤ score U T) :
    (completeTable U S k T).length ≤ score U (completeTable U S k T) := by
  induction k generalizing T with
  | zero => exact small
  | succ k ih =>
    rw [completeTable]
    cases e : failure U S T with
    | none => exact small
    | some r =>
      obtain ⟨u,v⟩ := insert h e
      exact ih u (Nat.succ_le_of_lt (lt_of_le_of_lt small v))

variable [Finite X] {U b f}
  (size : Nat.card X ≤ b) (base : Base (⊤ : Subgroup G) U)
include size base

theorem step {s : Record A G} (ok : Good U f s) (g : A) : Good U f (add U b f g s) := by
  unfold add
  split
  · exact ok
  have le : groupOf s.2 ≤ groupOf ((g::s.1).map f) := by
    rw [ok.1,List.map_cons,Short.extend]
    exact le_sup_right
  have h := completion size base (U.length*b) le (Nat.le_add_left _ _)
  exact ⟨h.1,h.2,height U _ le ok.2.2⟩

theorem good (L : List A) : Good U f (build U b f L) := by
  induction L with
  | nil => exact empty _ _
  | cons g L ih => exact step size base ih g

end QIso.Sims.Cache


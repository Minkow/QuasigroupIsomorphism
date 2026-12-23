import Quasigroup.KnownSweepCall

/-! Each materialized action has a faithful point record and a bound on its current subgroup. Stability under any embedding into the previous point group permits a new generating list at every round. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownSweep
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open Sweep KnownBoard Glue
variable {X Y : Type u} {s : State (Perm α)} {r : Perm α} {L : List (Perm α)}
open Grow Geometry Follow
variable [Fintype α] (law : Laws.{u} c) (w : Room n c ε)
    (count : Fintype.card α ≤ n) (room : Carry.volume l ≤ 2 * Real.logb 2 n)
    {A B : Set α} {P Q : Table α} {H : Stage P} {K : Stage Q} {a : Ink α}
set_option maxHeartbeats 3200000
variable (D : Run (Perm α) A B)

structure Enabled (D : Run (Perm α) A B) (l : List Axis.{u}) (n c : ℕ) (ε : ℝ) : Prop where
  faithful : D.map.Separates
  paid : Allocation l n c ε D.out

theorem based {J : Type u} [Group J] [Finite J] (f : Funded J l n c ε) (g : D.Good J) :
    Enabled D l n c ε := by
  refine ⟨g.1,?_⟩
  intro r L h
  obtain ⟨π,i⟩ := g.2 r L h
  exact f.restrict π i

variable {D} {A' B' : Set α} {D' : Run (Perm α) A' B'} (h : Enabled D l n c ε)

include h

theorem Enabled.transfer (win : Window n c ε)
    (p : ∀ (J : Type u) [Group J], D.Good J → D'.Good J) : Enabled D' l n c ε := by
  cases m : D.out with
  | none =>
    apply based D' (J := PUnit.{u+1}) (Funded.minimal win)
    apply p
    refine ⟨h.faithful,?_⟩
    rw [m]
    exact Based.empty _
  | some t =>
    obtain ⟨r,L⟩ := t
    apply based D' (h.paid r L m)
    apply p
    refine ⟨h.faithful,?_⟩
    rw [m]
    exact Based.initial _ _

theorem Enabled.reset (win : Window n c ε) : Enabled D.reset l n c ε :=
  h.transfer win fun _ _ g => g.reset

theorem Enabled.cast (a : A = A') (b : B = B') :
    Enabled (D.changeSets a b) l n c ε := by
  subst A' B'
  exact h

theorem Enabled.attach {x y : α} (hx : x ∉ A) (hy : y ∉ B) (win : Window n c ε) :
    Enabled (D.attach hx hy) l n c ε :=
  h.transfer win fun _ _ g => g.attach hx hy

end QIso.KnownSweep


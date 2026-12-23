import Quasigroup.KnownSweepEnabled

/-! The point filter retains the action on the exact coset supplied by the new color solver. -/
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
variable (a : Ink α) (out : State (Perm α)) (ok : (reply out).Correct (goal (.colors D a)))

def shade : Run (Perm α) A B :=
  ⟨out,D.map.below (s' := out) (fun g e => ((ok g).mpr e).choose)⟩

theorem shade_same (g : Perm α) :
    Has (shade D a out ok).out g ↔ Has (D.tint Run.member Run.member_ok a).out g :=
  (ok g).symm.trans (reference_iff (.colors D a) g).symm

theorem shade_reads (f : Perm α) :
    (shade D a out ok).Reads f ↔ D.Reads f ∧ ∀ x ∈ A, a.fit x (f x) := by
  rw [← D.reads_tint Run.member Run.member_ok a]
  constructor
  · rintro ⟨g,h,e⟩
    exact ⟨g,(shade_same D a out ok g).mp h,e⟩
  rintro ⟨g,h,e⟩
  exact ⟨g,(shade_same D a out ok g).mpr h,e⟩

theorem shade_enabled (h : Enabled D l n c ε) (win : Window n c ε) :
    Enabled (shade D a out ok) l n c ε := by
  apply h.transfer win
  intro J _ j
  have b := j.tint Run.member Run.member_ok a
  have le := fun g => (shade_same D a out ok g).mp
  exact ⟨fun g k u v e => b.1 g k (le g u) (le k v) e,b.2.sub le⟩

end QIso.KnownSweep


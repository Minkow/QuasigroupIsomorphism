import Quasigroup.KnownSweepTest
import Quasigroup.KnownBoardGuide

/-! Recognize both sorts of logged comparisons. Equality uses ordered pairs of letters while the color test uses the current carrier only. -/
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

def goal : Call α → Perm α → Prop
  | .equality D P Q => wanted D.map.letters.pairs (Motion.matchPair (read P id) (read Q id))
  | .colors D a => wanted D.map (Run.fits a)

def reference : Call α → State (Perm α)
  | .equality D P Q => (D.step P Q Run.member Run.member_ok).out
  | .colors D a => (D.tint Run.member Run.member_ok a).out

theorem reference_iff (j : Call α) (g : Perm α) : Has (reference j) g ↔ goal j g := by
  cases j with
  | equality D P Q =>
    exact D.map.letters.pairs.test_correct Run.member _ Run.member_ok
      (Motion.square_pair (read P id) (read Q id)) g
  | colors D a =>
    exact D.map.test_correct Run.member _ Run.member_ok (Run.rect a) g

def solve (j : Call α) (p : Allocation l n c ε j.input) :
    Output (goal j) n c ε := by
  have b := (j.size count).1
  cases j with
  | equality D P Q =>
    dsimp only [Call.positions] at b
    exact test law w count room b _ (Motion.square_pair (read P id) (read Q id))
      D.map.letters.pairs p
  | colors D a =>
    dsimp only [Call.positions] at b
    exact test law w count room b _ (Run.rect a) D.map p

theorem same (j : Call α) (p : Allocation l n c ε j.input) (g : Perm α) :
    Has (solve law w count room j p).state g ↔ Has (reference j) g :=
  ((solve law w count room j p).exactSet g).symm.trans (reference_iff j g).symm

end QIso.KnownSweep


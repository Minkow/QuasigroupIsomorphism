import Quasigroup.PointCodeModel
import Quasigroup.PointCodeStable

/-! The live comparison reads only the supplied tables. The group-law witness, order and mass are used to justify this call, without selecting a cover from an existential proof. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PointCode
open Equiv Carry AxisLift Geometry Follow
universe u v w t
variable {α : Type u} {l : List Axis.{u}} {a : Axis.{u}}
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000

open Factors Clifford PrimeCuts KnownBoard Short Schreier Glue
variable {n c : ℕ} {ε : ℝ} {d : Data α l}
  {H K : Subgroup (Perm α)} [Fintype α] {s s' : State (Perm α)}

open Grow Sweep
variable {A B A' B' I J : Set α} {U W : Finset α} {r : Perm α} {L : List (Perm α)}
    {P Q : Table α}

open KnownSweep
variable (law : Laws.{u} c) (w : Room n c ε)
    (count : Fintype.card α ≤ n) (room : Carry.volume l ≤ 2*Real.logb 2 n)
    {X Y : Type u}
set_option maxHeartbeats 4400000

def test [Fintype X] (bs : Nat.card X ≤ (n+n^2)^2) (R : X → Y → Prop)
    (q : Square R) {s : State (Perm α)} (F : Motion s X Y) (d : Data α l)
    (alloc : Accounts s d n c ε) : Output (wanted F R) n c ε :=
  match s,F,alloc with
  | none,_,_ =>
    ⟨none,0,fun _ => ⟨fun ⟨h,_⟩ => h,False.elim⟩,fun _ _ h => by contradiction,
      by rw [Nat.cast_zero]; unfold cost; positivity⟩
  | some (r,L),F,p =>
    let provision := (p r L rfl).prepare _ (permBase L) (internal L)
      (internal_all L) w.toWindow law room
    KnownSweep.compare law w count room bs R q F provision

def solve (j : Call α) (d : Data α l) (p : Accounts j.input d n c ε) :
    Output (goal j) n c ε := by
  have b := (j.size count).1
  cases j with
  | equality D P Q =>
    dsimp only [Call.positions] at b
    exact test law w count room b _ (Motion.square_pair (Grow.read P id) (Grow.read Q id))
      D.map.letters.pairs d p
  | colors D a =>
    dsimp only [Call.positions] at b
    exact test law w count room b _ (Run.rect a) D.map d p

theorem same (j : Call α) (d : Data α l) (p : Accounts j.input d n c ε) (g : Perm α) :
    Has (solve law w count room j d p).state g ↔ Has (reference j) g :=
  ((solve law w count room j d p).exactSet g).symm.trans (reference_iff j g).symm

end QIso.PointCode


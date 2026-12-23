import Quasigroup.NameLiftReturn
import Quasigroup.NameCacheWrite
import Quasigroup.SweepBelow

/-! Ask for color preservation in the current subgroup. The interface permits different actions after successive restrictions and is instantiated here for a faithful matrix action. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchWalk
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard NameLift Sweep
universe u v w t
variable {G : Type u} [Group G] {X Y Z D α β : Type u} {n c : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000

structure Access (G : Type u) [Group G] (n c : ℕ) (ε : ℝ) where
  ask : ∀ (T : List G) (X : Type u) [Fintype X] [MulAction (groupOf T) X],
    Nat.card X ≤ limit n ε → ∀ (C : Type u) (f h : X → C),
    Response (fun g : groupOf T => ∀ x, f x = h (g • x)) n c ε

def linear [Finite G] {l : List Axis.{u}} (a : NameBoard.Model G l n) (win : Ready n c ε)
    (law : Laws.{u} c) : Access G n c ε where
  ask T X _ _ cap C f h := by
    let q := NameBoard.filter (a.restrict (groupOf T)) win law cap 1 (internal T) f h
    exact ⟨q.state,q.spent,fun g => (and_iff_right (Range.any (b := (⟨1,T⟩ : Range G)) g)).symm.trans
      (q.correct g),q.compact,q.paid⟩

def way {r : G} {T : List G} (F : Motion (some (r,T)) X Y) :
    (⟨r,T⟩ : Range G).Way X Y where
  map := F.act
  triple p q s u e x := F.triple p q s u e.symm x _ (apply_symm_apply _ _).symm

def wants (F : Motion s X Y) (f : X → D) (h : Y → D) (g : G) :=
  ∃ p : Has s g, ∀ x, f x = h (F.act g p x)

def paint (a : Access G n c ε) [Fintype X] (F : Motion s X Y) (cap : Nat.card X ≤ limit n ε)
    (f : X → D) (h : Y → D) : Response (wants F f h) n c ε := by
  cases s with
  | none =>
    refine ⟨none,0,fun _ => ⟨fun ⟨p,_⟩ => p,fun p => False.elim p⟩,
      (fun _ _ e => by cases e),?_⟩
    rw [Nat.cast_zero]
    unfold NameBoard.budget
    positivity
  | some z =>
    obtain ⟨r,T⟩ := z
    let b : Range G := ⟨r,T⟩
    let u := way F
    letI := u.action
    let q := a.ask T X cap D f (fun x => h (u.root x))
    apply b.restore q (fun _ p => p.choose)
    intro g
    change (∀ x, f x = h (u.root (g • x))) ↔ u.Good (fun e => ∀ x, f x = h (e x)) (b.atKey g)
    exact Iff.trans (forall_congr' fun x => by rw [u.apply]) (u.key (P := fun e => ∀ x, f x = h (e x)) g).symm
end QIso.BatchWalk


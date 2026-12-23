import Quasigroup.NameLiftTrack

/-! A layer query either rules out every genuine answer or returns a new action on all its rows. A response is read as a generator list and a representative. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameLift
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard
universe u v w t
variable {G : Type u} [Group G] {I J X Y Z W : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 320000
variable {b : Range G}
variable [Finite G] {l : List Axis.{u}} (a : NameBoard.Model G l n)
    (w : NameBoard.Ready n c ε) (law : KnownBoard.Laws.{u} c)

namespace Range.Way
variable {P : G → Prop} {R : G → I → J → Prop}
    [Fintype I] [Fintype J] (F : b.Way X Y) (A : Rows I X) (B : Rows J Y)

structure Extends (P : G → Prop) (R : G → I → J → Prop) : Prop where
  old : ∀ g, P g → b.has g
  keep : ∀ g, ∀ p : b.has g, P g → A.Preserves B (F.map g p)
  rows : ∀ g, ∀ p : b.has g, P g → ∀ i j, R g i j → Move (F.map g p) (A.row i) (B.row j)


def read (v : F.Extends A B P R) (s : State G) (ok : (reply s).Correct (F.aligns A B)) (len : Compact n s) :
    Track P R n := by
  have good (g : G) (h : P g) := (ok g).mp ⟨v.old g h,v.keep g _ h⟩
  rcases s with _|⟨u,S⟩
  · exact .dead (fun g h => good g h)
  let d : Range G := ⟨u,S⟩
  have m : ∀ g, d.has g → F.aligns A B g := fun g h => (ok g).mpr h
  refine .live d ⟨F.induced A B m,len u S rfl,good,?_⟩
  intro g p h i j r
  exact (F.induced_iff A B m p (v.old g h) i j).mpr (v.rows g _ h i j r)

def advance (v : F.Extends A B P R) [Fintype X] [DecidableEq X] (cap : Nat.card X ≤ NameBoard.limit n ε)
    (left : Nat.card I ≤ 2^(2*costLog n)) (right : Nat.card J ≤ 2^(2*costLog n)) :
    Bill (Track P R n) 1 n c ε :=
  Bill.ofResponse (F.align a w law cap A B left right) (F.read A B v)
end Range.Way

end QIso.NameLift


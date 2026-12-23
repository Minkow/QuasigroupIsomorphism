import Quasigroup.JointFourthList
import Quasigroup.TwinLinkTest

/-! A product is accepted immediately. In every other case, the kernel tests and the cyclic quotient test decide the actual transport obligation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

open Twins
variable {q : ℕ} (s : Q.Input)
  (F : Q.SideProfile m q k) (H : Q.flip.SideProfile m q k)
  (l : F.recoveredN) (r : H.recoveredN)
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 620000

def checkLink (bad : ¬ (F.pair H Q.marginalPair).Full) :
    F.LinkTest H Q.marginalPair bad :=
  let c := F.fourthCore H Q.marginalPair l r
  let d := (Q.slotTrack.down F.R).project (Q.meetingInput s) c.X
  let e := (Q.flip.slotTrack.down H.R).project (Q.meetingInput s) c.Y
  F.probe H Q.marginalPair bad c d e

structure LinkScreen where
  test : Bool
  correct : test = true ↔ Nonempty (Q.Link F H)
  result : test = true → Q.Link F H

def screen : Q.LinkScreen F H := by
  by_cases h : Q.isProduct s F = true
  · let d : Q.Link F H := fun bad => (bad ((Q.isProduct_iff s F H).mp h)).elim
    exact ⟨true,iff_of_true rfl ⟨d⟩,fun _ => d⟩
  let n := mt (Q.isProduct_iff s F H).mpr h
  let z := Q.checkLink s F H l r n
  let d := fun a : z.test = true => (fun _ => z.result a : Q.Link F H)
  exact ⟨z.test,⟨fun a => ⟨d a⟩,fun ⟨m⟩ => z.valid.mpr ⟨m n⟩⟩,d⟩

end QIso.Tensor.Problem

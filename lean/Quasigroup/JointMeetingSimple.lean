import Quasigroup.JointCopySolver
import Quasigroup.CyclicHomTest

/-! Each factor stays irreducible on the fourth derived group, and the same holds for its contragredient. -/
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

open Twins Invariants BlockTest
open scoped Matrix
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

variable {Q} {q : ℕ} (F : Q.SideProfile m q k) (H : Q.flip.SideProfile m q k)
  (l : F.recoveredN) (r : H.recoveredN)
  (s : Q.Input) (a : Q.Base k) (b : Q.flip.Base k)

def fourthOnX (Q : Problem.{u,v,w} p) : DistribMulAction Q.meeting Q.X :=
  DistribMulAction.compHom _ Q.meetingX

def fourthOnY (Q : Problem.{u,v,w} p) : DistribMulAction Q.meeting Q.Y :=
  DistribMulAction.compHom Q.flip.X Q.meetingY

include l r

theorem firstSimple (irr : ¬ Reducible (Q.preimage F.R) p Q.X) :
    letI := Q.fourthOnX
    CyclicScan.Simple Q.meeting Q.X := by
  letI := Q.fourthOnX
  apply from_simple (p := p)
  rintro ⟨U,t,h,k⟩
  apply irr
  refine ⟨U,?_,h,k⟩
  intro g x m
  let C := F.fourthCore H Q.marginalPair l r
  obtain ⟨z,d⟩ := C.left (onMarginal F.R g)
  exact (show z • x = g • x from DFunLike.congr_fun
    (congrArg (fun a : F.R => a.val.val) d) x) ▸ t z x m

theorem secondSimple (irr : ¬ Reducible (Q.flip.preimage H.R) p Q.flip.X) :
    letI := Q.fourthOnY
    CyclicScan.Simple Q.meeting Q.Y := by
  letI := Q.fourthOnY
  apply from_simple (p := p)
  rintro ⟨U,t,h,k⟩
  apply irr
  refine ⟨U,?_,h,k⟩
  intro g x m
  let C := F.fourthCore H Q.marginalPair l r
  obtain ⟨z,d⟩ := C.right (onMarginal H.R g)
  exact (show Q.meetingY z x = g • x from DFunLike.congr_fun
    (congrArg (fun a : H.R => a.val.val) d) x) ▸ t z x m

end QIso.Tensor.Problem

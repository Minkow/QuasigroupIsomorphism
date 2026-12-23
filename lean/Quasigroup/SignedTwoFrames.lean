import Quasigroup.SignedOneFrame

/-! The two-factor protected frame comes with its actual image index,
faithfulness, and vanishing first cohomology of the tensor square. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]


open Gluing Gluing.Patch
attribute [local instance] Tensor.diagonal
variable {K' : Type t} [Field K'] {I' : Type j} [Fintype I'] [DecidableEq I']
  [DistribMulAction G (V I' K')] {s' : Shape K'}
  {F : Component s I G} {C : Set I} {form : Bool} {H : Subgroup G}
  {F' : Component s' I' G} {form' : Bool} {C' : Set I'}

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K] [Module (ZMod p) K']

open Module Congruence
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
variable [Finite G] [Finite K] [Finite K'] [CharP K p] [CharP K' p]

def Duo.two_frames (t : Duo F form C F' form' C' H)
    (h : HasRoots F form C) (h' : HasRoots F' form' C')
    (large : 9 ≤ Fintype.card C) (large' : 9 ≤ Fintype.card C') :
    letI := t.moduleAction
    letI := t.swap.moduleAction
    Envelope p H (Block C K × Block C' K') (Option (Tags p K form ⊕ Tags p K' form'))
      (Nat.card (V C K)^3 * Nat.card (V C' K')^3) := by
  letI := t.moduleAction
  letI := t.swap.moduleAction
  letI := F.reduced form C
  letI := F'.reduced form' C'
  let A := h.one_frame (p := p) large
  let B := h'.one_frame (p := p) large'
  have r := t.separate
  exact {
    frame := stack A.frame B.frame
    faithful := t.faithful
    contains := r.ambient A.contains B.contains
    price := (r.index (D := A.frame) (E := B.frame)).trans (Nat.mul_le_mul A.price B.price)
    square := t.square h h' large large' }

end QIso.Signed

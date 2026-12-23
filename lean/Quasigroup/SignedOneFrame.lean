import Quasigroup.SignedCompile
import Quasigroup.SignedDuoSquare

/-! On a retained factor every field of the congruence input follows
from the original roots and the rank test. -/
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

def HasRoots.one_frame (h : HasRoots F form C) (large : 9 ≤ Fintype.card C) :
    letI := F.reduced form C
    Envelope p (F.region form C) (Block C K) (Tags p K form) (Nat.card (V C K)^3) := by
  letI := F.reduced form C
  have all := F.active_total form C
  exact {
    frame := coreFrame p s C form
    faithful := faithful_block F form C
    contains := Component.core all
    price := h.active.core_index all (by omega)
    square := (h.block (p := p) large).square }

namespace Duo
variable (t : Duo F form C F' form' C' H)
include t

omit [Finite G] [Finite K] [Finite K'] [Module (ZMod p) K] [Module (ZMod p) K']
    [CharP K p] [CharP K' p] in
theorem separate :
    letI := t.moduleAction
    letI := t.swap.moduleAction
    letI := F.reduced form C
    letI := F'.reduced form' C'
    Separate (Subgroup.inclusion t.sub) (Subgroup.inclusion t.swap.sub)
      (Block C K) (Block C' K') := by
  letI := t.moduleAction
  letI := t.swap.moduleAction
  letI := F.reduced form C
  letI := F'.reduced form' C'
  exact ⟨t.joint,t.compatible,t.swap.compatible,t.swap.other,t.other⟩

end Duo

end QIso.Signed

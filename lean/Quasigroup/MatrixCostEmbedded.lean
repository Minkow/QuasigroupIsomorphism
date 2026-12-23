import Quasigroup.CallCostSeries
import Quasigroup.TrackedWord

/-! Propagate an actual counted answer through an embedding, a subquotient and a restriction to the current subgroup. Each erasure returns the specified solver on the same input. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixCost
open Short Schreier Glue Gluing Gluing.Calls Tensor Mixed CallCost
attribute [local instance] Tensor.diagonal
universe u v w r t
variable {J : Type w} [Group J] {C : Type w} [Group C]
  {M Y : Type v} [AddCommGroup M] [AddCommGroup Y]
  [DistribMulAction C M] [DistribMulAction J Y]
  {π : J →* C} {D E : AddSubgroup M} {n b c : ℕ}
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 139000
set_option synthInstance.maxSize 9500

def Meter (s : Embedded C M) (b : ℕ) :=
  ∀ (J : Type w) [Group J] [Finite J] (x : Input J) (π : J →* C) (inj : Function.Injective π),
    letI := DistribMulAction.compHom M π
    ∀ (Y : Type v) [AddCommGroup Y] [Finite Y] [DistribMulAction J Y] (R : Section J M Y)
      (P : Patch J Y) (w : Y),
      {a : P.Counted w b // a.reply = s J x π inj Y R P w}

namespace Meter
variable {s : Embedded C M} (u : Meter s b)

def down {A : Type v} [AddCommGroup A] [DistribMulAction C A]
    (T : Section C M A) : Meter (s.down T) b := by
  intro J _ _ x π inj Y _ _ _ R P w
  letI := DistribMulAction.compHom M π
  letI := DistribMulAction.compHom A π
  exact u J x π inj Y ((onEmbedding π T).trans R) P w

def widen (h : b ≤ c) : Meter s c := by
  intro J _ _ x π inj Y _ _ _ R P w
  let y := u J x π inj Y R P w
  exact ⟨y.1.widen h,y.2⟩

variable [Finite J] [Finite Y] (x : Input J) (inj : Function.Injective π) (R : Within π M Y)

def factor : Task J Y b := by
  letI := DistribMulAction.compHom M π
  intro S P w
  let a := u _ (x.localize S) (π.comp (groupOf S).subtype)
    (inj.comp (groupOf S).subtype_injective) Y (R.restrict (groupOf S)) P w
  exact ⟨listReply a.1.reply.val a.1.reply.property,⟨a.1.calls,Nat.lt_succ_of_le a.1.within⟩⟩

theorem erases : erase (u.factor x inj R) = s.factor x inj R := by
  letI := DistribMulAction.compHom M π
  funext S P w
  let a := u _ (x.localize S) (π.comp (groupOf S).subtype)
    (inj.comp (groupOf S).subtype_injective) Y (R.restrict (groupOf S)) P w
  exact congrArg (fun y : P.Solution w => listReply y.val y.property) a.2

end Meter

end QIso.MatrixCost


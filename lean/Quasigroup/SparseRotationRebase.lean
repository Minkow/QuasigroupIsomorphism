import Quasigroup.SparseRotationMatch

/-! Changing the two origins adjusts the requested alignment by exactly the same signed difference as in the computed affine action. -/
set_option autoImplicit false
namespace QIso.SparseRotation
open Shifts
universe u v w t r
variable {R : Type u} [AddCommGroup R] [LinearOrder R] {Z : Type v} [LinearOrder Z]
set_option maxHeartbeats 620000

variable {Y : Type w}

omit [LinearOrder R] in
theorem compare_shift (F H : R → Y) (a : R) :
    Compare (rotate F a) (rotate H a) ↔ Compare F H := by
  have t : rotate F a = rotate H a ↔ F = H := by
    refine ⟨fun e => funext fun j => ?_,fun e => congrArg (fun f => rotate f a) e⟩
    simpa only [rotate,sub_add_cancel] using congrFun e (j-a)
  rw [Compare,Compare,t,period_iff,period_iff]

theorem rebase {W V : Bag R Z} (p : Present W) (q : Present V)
    {F H : R → Z → ℤ} {a b : R}
    (u : counts W = rotate F a) (v : counts V = rotate H b) (e : R) :
    Compare F (rotate H e) ↔ tag W = tag V ∧
      ((tag W).isSome = true → time V = time W + (e+a-b)) := by
  rw [←match_iff p q,u,v,rotate_add,sub_add_cancel,add_comm e a,←rotate_add,compare_shift]

end QIso.SparseRotation


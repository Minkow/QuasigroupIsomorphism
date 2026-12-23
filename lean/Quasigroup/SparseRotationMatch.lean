import Quasigroup.SparseRotationPeriod
import Quasigroup.SparseRotationMinimum

/-! Compare two count strings at a specified shift. A periodic pair needs no shift equation. On free rows the equation determines the shift uniquely. -/
set_option autoImplicit false
namespace QIso.SparseRotation
open Shifts
universe u v w t r
variable {R : Type u} [AddCommGroup R] [LinearOrder R] {Z : Type v} [LinearOrder Z]
set_option maxHeartbeats 620000

variable {W V : Bag R Z}

theorem rigid (p : Present W) (q : Present V) (v : ¬Periodic (counts V)) (b : R) :
    counts W = rotate (counts V) b ↔
      label W (time W) = label V (time V) ∧ time V = time W + b := by
  constructor
  · intro e
    have h := invariant p q e.symm
    have t := (same.mp h).symm
    rw [e,rotate_add] at t
    exact ⟨h,unique (T := rotate (counts V) (time W+b)) v (congrFun t) (fun _ => rfl)⟩
  rintro ⟨u,t⟩
  have h := same.mp u
  rw [t,←rotate_add] at h
  have e := congrArg (fun f => rotate f (-(time W))) h
  dsimp only at e
  rw [rotate_add,rotate_add,neg_add_cancel] at e
  funext j
  simpa only [rotate,add_zero] using congrFun e j

theorem match_iff (p : Present W) (q : Present V) (b : R) :
    Compare (counts W) (rotate (counts V) b) ↔
      tag W = tag V ∧ ((tag W).isSome = true → time V = time W + b) := by
  have mix (h : counts W = rotate (counts V) b) : Periodic (counts W) ↔ Periodic (counts V) :=
    h ▸ period_iff _ _
  by_cases w : Periodic (counts W)
  · by_cases v : Periodic (counts V)
    · simp [Compare,period_iff,w,v,tied p w,tied q v]
    · have ne : counts W ≠ rotate (counts V) b := fun e => v ((mix e).mp w)
      simp [Compare,period_iff,ne,v,tied p w,free q v]
  · by_cases v : Periodic (counts V)
    · have ne : counts W ≠ rotate (counts V) b := fun e => w ((mix e).mpr v)
      simp [Compare,w,ne,free p w,tied q v]
    · simp [Compare,w,free p w,free q v,rigid p q v]

end QIso.SparseRotation


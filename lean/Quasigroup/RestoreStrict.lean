import Quasigroup.RestoreCheck

/-! Check every hit even when an earlier hit masks it. For sections this is equivalent to checking each complete restriction on its own domain. -/
set_option autoImplicit false
namespace QIso.Restore
universe u v w t
variable {A : Type u} {Z : Type v} (l : List (Entry A Z)) (p f : A → Z)

def Sections := ∀ g ∈ l, Function.LeftInverse g.read g.write

variable [DecidableEq A] [DecidableEq Z] (xs : List A)

def every := xs.all fun x => l.all fun g =>
  if g.write (g.read x) = x then decide (g.value (g.read x) = f x) else true

def strict := verify xs l p f && every l f xs

variable (full : ∀ x, x ∈ xs)
include full in
theorem every_iff (a : Sections l) : every l f xs = true ↔ Sound l f := by
  rw [every,List.all_eq_true]
  simp only [List.all_eq_true]
  constructor
  · intro h g u y
    have b := h (g.write y) (full _) g u
    rw [a g u y,if_pos rfl,decide_eq_true_eq] at b
    exact b
  intro h x _ g u
  split
  next e => exact decide_eq_true ((h g u _).trans (congrArg f e))
  rfl

include full in
theorem strict_iff (a : Sections l) :
    strict l p f xs = true ↔ Sound l f ∧ Catches l p f := by
  rw [strict,Bool.and_eq_true,verification full,every_iff l f xs full a,and_comm]
  exact and_congr_right fun r => exact_iff l p f r

end QIso.Restore


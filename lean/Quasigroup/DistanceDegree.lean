import Mathlib.Algebra.Group.ForwardDiff

/-! Degree by additive differences. A direct product rule avoids choosing polynomial coordinates and applies without division in characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}

def Degree : ℕ → (X → R) → Prop
  | 0, f => ∀ x h, f (x+h) = f x
  | a+1, f => ∀ h, Degree a (fwdDiff h f)

namespace Degree

theorem zero (u : Degree 0 f) (x y : X) : f x = f y := by
  simpa using u y (x-y)

theorem const (a : ℕ) (v : R) : Degree a (fun _ : X => v) := by
  induction a generalizing v with
  | zero => exact fun _ _ => rfl
  | succ a ih =>
    intro h
    rw [fwdDiff_const]
    exact ih _

theorem add (u : Degree a f) (v : Degree a g) :
    Degree a (fun x => f x+g x) := by
  induction a generalizing f g with
  | zero =>
    intro x h
    dsimp only
    rw [u x h,v x h]
  | succ a ih =>
    intro h
    change Degree a (fwdDiff h (f+g))
    rw [fwdDiff_add]
    exact ih (u h) (v h)

theorem sub (u : Degree a f) (v : Degree a g) :
    Degree a (fun x => f x-g x) := by
  induction a generalizing f g with
  | zero =>
    intro x h
    dsimp only
    rw [u x h,v x h]
  | succ a ih =>
    intro h
    have e : fwdDiff h (fun x => f x-g x) =
        fun x => fwdDiff h f x - fwdDiff h g x := by
      funext x
      simp only [fwdDiff]
      abel
    rw [e]
    exact ih (u h) (v h)

theorem shift (u : Degree a f) (t : X) : Degree a (fun x => f (x+t)) := by
  induction a generalizing f with
  | zero => exact fun x h => zero u _ _
  | succ a ih =>
    intro h
    have e : fwdDiff h (fun x => f (x+t)) = fun x => fwdDiff h f (x+t) := by
      funext x
      simp only [fwdDiff,add_right_comm x h t]
    rw [e]
    exact ih (u h)

end Degree

end QIso.Distance


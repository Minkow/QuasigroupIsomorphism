import Quasigroup.InterpolateComplete

/-! The final check uses every input. It accepts exactly affine maps at or above the integer threshold. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
variable {R : X → Finset Y} {b : ℕ} {xs : List X}

def Aff (f : X → Y) : Prop := ∃ (L : X →+ Y) (c : Y), ∀ x, f x = L x + c

def winning (R : X → Finset Y) (f : X → Y) := univ.filter fun x => f x ∈ R x

def Enough (b : ℕ) (R : X → Finset Y) (f : X → Y) :=
  Fintype.card X ≤ b*(winning R f).card

def check (b : ℕ) (R : X → Finset Y) (f : X → Y) : Bool :=
  decide ((∀ x y, f (x+y)+f 0 = f x + f y) ∧ Fintype.card X ≤ b*(winning R f).card)

omit [DecidableEq X] [Fintype X] [DecidableEq Y] [Fintype Y] in
theorem affine_iff (f : X → Y) : Aff f ↔ ∀ x y, f (x+y)+f 0 = f x + f y := by
  constructor
  · rintro ⟨L,c,h⟩ x y
    rw [h,h,h,h,map_add,map_zero]; abel
  intro h
  let L : X →+ Y := {
    toFun := fun x => f x - f 0
    map_zero' := sub_self _
    map_add' := by
      intro x y
      change f (x+y) - f 0 = _
      rw [eq_sub_of_add_eq (h x y)]
      abel }
  exact ⟨L,f 0,fun _ => (sub_add_cancel _ _).symm⟩

omit [Fintype Y] [DecidableEq X] in
theorem check_iff (f : X → Y) : check b R f = true ↔ Aff f ∧ Enough b R f := by
  rw [check,decide_eq_true_eq,affine_iff]
  rfl

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] [DecidableEq X] in
theorem win_iff (R : X → Finset Y) (f : X → Y) (x : X) :
    x ∈ winning R f ↔ f x ∈ R x := by simp [winning]

end QIso.Interpolate


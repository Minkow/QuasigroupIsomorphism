import Quasigroup.MillerTable

/-! Search a supplied enumeration for a value with a prescribed property. This implements division in a finite quasigroup using only multiplication. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α]
  {P Q R : Table α} {n : ℕ}

variable (d : Miller.Order α)

def locate (c : α → Prop) [DecidablePred c] (h : ∃ x, c x) : {x // c x} :=
  match e : d.list.find? (fun x => decide (c x)) with
  | some x => ⟨x,by simpa only [decide_eq_true_eq] using List.find?_some e⟩
  | none => False.elim (by
      obtain ⟨x,u⟩ := h
      exact List.find?_eq_none.mp e x (d.full x) (decide_eq_true u))

def inverse (f : α → α) (h : Function.Bijective f) : Perm α where
  toFun := f
  invFun y := (locate d (fun x => f x = y) (h.2 y)).val
  left_inv x := h.1 (locate d (fun z => f z = f x) (h.2 _)).property
  right_inv y := (locate d (fun x => f x = y) (h.2 _)).property

variable (P : Table α)

def left (x : α) := inverse d _ (P.left x)
def right (y : α) := inverse d _ (P.right y)

omit [Fintype α]
theorem left_eq (x : α) : left d P x = P.L x := Equiv.ext (fun _ => rfl)
theorem right_eq (x : α) : right d P x = P.Rgt x := Equiv.ext (fun _ => rfl)

end QIso.Latin


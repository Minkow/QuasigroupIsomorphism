import Quasigroup.MiddlePanel

/-! An occurrence remembers both its input and output alphabet and the action of every map, with their order and coincidences. Forgetting this last field would identify repeated isomorphic slots. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Panel
open Finset Plot Palette Concentration
universe u v w i j
variable {s t a b : Shape.{u}} {B C : Block.{u}} {L : Type v} {r W d p : ℕ}
  {η ζ : ℝ}

structure Slot (L : Type v) where
  src : Block.{u}
  dst : Block.{u}
  action : L → (src.V ≃+ dst.V)

def slot (e₀ : Move s t) (f : L → Move s t) (z : Focus s) : Slot L :=
  ⟨z.axis,(z.send e₀).axis,fun i => z.rebase (f i) (z.send e₀) (z.unique _ _)⟩

theorem first (e₀ : Move s t) (f : L → Move s t) (v : B.V ≃+ C.V)
    (d : L → B.V ≃+ C.V) :
    slot (.cons v e₀) (fun i => .cons (d i) (f i)) .here =
      (⟨B,C,d⟩ : Slot L) := rfl

theorem next (e₀ : Move s t) (f : L → Move s t) (v : B.V ≃+ C.V)
    (d : L → B.V ≃+ C.V) (z : Focus s) :
    slot (.cons v e₀) (fun i => .cons (d i) (f i)) (.next z) =
      slot e₀ f z := by
  have eq (g : Move s t) (u : B.V ≃+ C.V) (w : Focus t) (q : z.send g = w) :
      (Focus.next (B := B) z).rebase (.cons u g) (.next (B := C) w)
        (congrArg (Focus.next (B := C)) q) = z.rebase g w q := by
    cases q
    rfl
  change Slot.mk z.axis (z.send e₀).axis (fun i => _) = _
  exact congrArg (Slot.mk z.axis (z.send e₀).axis) (funext (fun i => eq (f i) (d i) _ (z.unique _ _)))

end QIso.Panel


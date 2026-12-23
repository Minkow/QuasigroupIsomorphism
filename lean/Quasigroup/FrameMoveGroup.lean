import Quasigroup.FrameMoveProduct

/-! All endomorphisms used here are invertible. Their multiplication convention agrees with the left action on cells and the left cosets returned by Schreier search. -/
set_option autoImplicit false
namespace QIso.Plot.Move
open Finset
universe u v w
variable {s t r : Shape.{u}} {B C : Block.{u}} {Z : Type v}

instance : Group (Move s s) where
  mul e f := f.trans e
  one := refl s
  inv := reverse
  one_mul e := detect (e := e.trans (refl s)) (fun x => by simp)
  mul_one e := detect (e := (refl s).trans e) (fun x => by simp)
  mul_assoc e f g := detect (e := g.trans (f.trans e))
    (f := (g.trans f).trans e) (fun x => by simp)
  inv_mul_cancel e := detect (e := e.trans e.reverse) (f := refl s) (fun x => by simp)

@[simp] theorem mul_apply (e f : Move s s) (x : Cell s) :
    (e*f).act x = e.act (f.act x) := trans_apply f e x

@[simp] theorem one_apply (x : Cell s) : (1 : Move s s).act x = x := refl_apply x

@[simp] theorem inv_apply (e : Move s s) (x : Cell s) : (e⁻¹).act x = e.act.symm x :=
  reverse_apply e x

instance : DistribMulAction (Move s s) (Cell s) where
  smul e x := e.act x
  one_smul := one_apply
  mul_smul := mul_apply
  smul_zero e := map_zero e.act
  smul_add e x y := map_add e.act x y

instance : FaithfulSMul (Move s s) (Cell s) := ⟨fun h => detect h⟩

instance : Finite (Move s t) :=
  Finite.of_injective (fun e : Move s t => (e.act : Cell s → Cell t))
    (fun _ _ h => detect (congrFun h))

def based (e₀ : Move s t) : Move s s ≃ Move s t where
  toFun h := h.trans e₀
  invFun f := f.trans e₀.reverse
  left_inv _ := detect (fun x => by simp)
  right_inv _ := detect (fun x => by simp)

theorem at_base (e₀ : Move s t) (h : Move s s) (x : Cell s) :
    (e₀.based h).act x = e₀.act (h • x) := trans_apply h e₀ x

end QIso.Plot.Move


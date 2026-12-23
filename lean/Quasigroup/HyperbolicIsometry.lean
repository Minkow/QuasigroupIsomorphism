import Quasigroup.HyperbolicMove

/-! The elementary move preserves the full form. For a skew shape we also check the quadratic refinement independently of the characteristic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic Matrix
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}

theorem Flat.isometry (h : Flat s u v) (x y : V I K) :
    s.form (move s u v x) (move s u v y) = s.form x y := by
  rw [move,s.form_add,s.form_add,scale,scale,h.first,flip s (move s u v y) v,
    h.second,move,s.add_form,s.add_form,scale',scale',map_neg,s.invol,flip s u x]
  ring

theorem Flat.quadratic (h : Flat s u v) (sk : s.Skew) (x : V I K) :
    singular (move s u v x) = singular x := by
  rw [move,polar sk,polar sk,square,square,h.fst.quad sk,h.snd.quad sk,
    s.form_add,scale,scale',scale',scale',h.swap.perp,flip s u x,sk.eta]
  simp only [sk.identity]
  ring

abbrev Aut (I K : Type*) [Field K] := V I K ≃ₗ[K] V I K

def Flat.aut (h : Flat s u v) : Aut I K where
  toFun := move s u v
  invFun := move s u (-v)
  left_inv := h.undo
  right_inv x := by simpa only [neg_neg] using h.minus.undo x
  map_add' := move_add s u v
  map_smul' := move_smul s u v

theorem Flat.eval (h : Flat s u v) (x : V I K) : h.aut x = move s u v x := rfl

theorem Flat.inv (h : Flat s u v) : h.aut⁻¹ = h.minus.aut := by
  apply LinearEquiv.ext
  intro x
  rfl

theorem Flat.fix (h : Flat s u v) (hu : s.form u z = 0) (hv : s.form v z = 0) :
    h.aut z = z := move_fix hu hv

end QIso.Hyperbolic


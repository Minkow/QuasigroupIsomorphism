import Quasigroup.SignedWeights
import Quasigroup.SignedRoot

/-! The two coefficients of an elementary move in a common notation. The field involution and the symmetry scalar are kept explicit. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

theorem atom_left (s : Shape K) (d : Side) (i : I) (x : K) (z : V I K) :
    s.form (atom d i x) z = x * s.σ (twin s d i z) := by
  cases d
  · change (Pi.single i x : I → K) ⬝ᵥ (s.σ ∘ z.2) - s.η * ((0 : I → K) ⬝ᵥ (s.σ ∘ z.1)) =
      x * s.σ (1*z.2 i)
    rw [single_dotProduct,zero_dotProduct,mul_zero,sub_zero,one_mul]
    rfl
  change ((0 : I → K) ⬝ᵥ (s.σ ∘ z.2)) - s.η * ((Pi.single i x : I → K) ⬝ᵥ (s.σ ∘ z.1)) =
    x * s.σ (-s.σ s.η * z.1 i)
  rw [single_dotProduct,zero_dotProduct,Function.comp_apply,map_mul,map_neg,s.invol]
  ring

theorem atom_right (s : Shape K) (d : Side) (i : I) (x : K) (z : V I K) :
    s.form z (atom d i x) = -(s.star x * twin s d i z) := by
  have h := signal_atom s d i x z
  rw [weight_coeff] at h
  change -s.form z (atom d i x) = _ at h
  apply neg_injective
  rw [h,neg_neg]
  change _ = s.η*s.σ x * (sign s d * row (opp d) i z)
  ac_rfl

theorem paired_move (s : Shape K) (d e : Side) (i j : I) (x : K) (v : V I K) :
    push s d i (atom e j x) v =
      v + atom d i (s.star x * twin s e j v) + atom e j (x * twin s d i v) := by
  rw [push_atom,weight_coeff]
  have a : s.η * sign s e * s.σ x * row (opp e) j v = s.star x * twin s e j v := by
    change _ = s.η * s.σ x * (sign s e * row (opp e) j v)
    ac_rfl
  rw [a,mul_assoc x]
  rfl

theorem twin_left (s : Shape K) (d e : Side) (ne : i ≠ j) (x : K) (v : V I K) :
    twin s d i (push s d i (atom e j x) v) = twin s d i v := by
  rw [paired_move,map_add,map_add]
  change _ + sign s d * row (opp d) i (atom d i _) + sign s d * row (opp d) i (atom e j _) = _
  rw [row_opp,row_away _ _ ne,mul_zero,add_zero,add_zero]

theorem twin_right (s : Shape K) (d e : Side) (ne : i ≠ j) (x : K) (v : V I K) :
    twin s e j (push s d i (atom e j x) v) = twin s e j v := by
  rw [paired_move,map_add,map_add]
  change _ + sign s e * row (opp e) j (atom d i _) + sign s e * row (opp e) j (atom e j _) = _
  rw [row_opp,row_away _ _ ne.symm,mul_zero,add_zero,add_zero]

end QIso.Signed

import Quasigroup.SignedWeights
import Quasigroup.SignedOrbitIdentity

/-! Pass through the same marker in the two opposite directions.
Only one of the two arrows survives in each ordered product. -/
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

theorem crossed (s : Shape K) (d e f : Side) (ik : i ≠ k) (il : i ≠ j) (kl : k ≠ j)
    (x y : K) (z : V I K) :
    diff s d i e k x (diff s (opp d) i f j y z) =
      atom e k (x * sign s d * (weight s f y * row (opp f) j z)) := by
  rw [diff_apply s (opp d),map_add,diff_miss _ _ _ _ il kl,add_zero,diff_apply,
    remote _ _ _ ik.symm,map_zero,zero_add,row_self,signal_atom]

theorem bracket (s : Shape K) (d e f : Side) (ik : i ≠ k) (il : i ≠ j) (kl : k ≠ j)
    (x : K) :
    diff s d i e k x * diff s (opp d) i f j 1 - diff s (opp d) i f j 1 * diff s d i e k x =
      diff s e k f j (s.σ (x * sign s d)) := by
  apply AddMonoidHom.ext
  intro z
  have v := crossed s (opp d) f e il ik kl.symm 1 x z
  rw [opp_opp,one_mul] at v
  change diff s d i e k x (diff s (opp d) i f j 1 z) -
    diff s (opp d) i f j 1 (diff s d i e k x z) = _
  rw [crossed _ _ _ _ ik il kl,v,diff_apply,signal_atom,weight_first,weight_second,
    neg_mul,neg_mul,map_neg,sub_eq_add_neg]
  simp only [mul_assoc]

theorem kills_left (s : Shape K) (d e f : Side) (ik : i ≠ k) (il : i ≠ j) (kl : k ≠ j)
    (x y : K) : diff s e k f j x * diff s d i e k y = 0 := by
  apply AddMonoidHom.ext
  intro z
  rw [prod_apply,diff_apply s d,map_add,diff_miss _ _ _ _ ik.symm il.symm,
    diff_same _ _ _ kl,zero_add]
  rfl

theorem kills_right (s : Shape K) (d e f : Side) (ik : i ≠ k) (il : i ≠ j) (kl : k ≠ j)
    (x y : K) : diff s e k f j x * diff s d i f j y = 0 := by
  apply AddMonoidHom.ext
  intro z
  rw [prod_apply,diff_apply s d,map_add,diff_miss _ _ _ _ ik.symm il.symm,
    diff_own _ _ _ kl,zero_add]
  rfl


end QIso.Signed

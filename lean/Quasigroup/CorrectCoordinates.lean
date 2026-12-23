import Quasigroup.CorrectPrimitive

/-! Every normalized quadratic has its first differences determined by their affine coordinate data. The coordinate direction need not have odd order. -/
set_option autoImplicit false
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]


def axis (i : Fin r) : Address n r := Pi.single i 1

theorem basis (x : Address n r) :
    (∑ i, (x i).val • (axis i : Address n r)) = x := by
  funext j
  simp only [sum_apply,Pi.smul_apply]
  simp only [nsmul_eq_mul,ZMod.natCast_zmod_val]
  simp [axis,Pi.single_apply,mul_ite]

theorem expand (g : Address n r →+ ZMod n) (x : Address n r) :
    g x = ∑ j, x j * g (axis j) := by
  conv_lhs => rw [← basis x]
  simp only [map_sum,map_nsmul]
  simp only [nsmul_eq_mul,ZMod.natCast_zmod_val]

omit [NeZero n] in
theorem affine_diff {q : Address n r → ZMod n} (u : Degree 2 q) (a : Address n r)
    (f : Address n r → ZMod n) (e : f = fwdDiff a q) (x y : Address n r) :
    f (x+y) - f 0 = (f x - f 0) + (f y - f 0) := by
  subst f
  have b := (u a y).zero x 0
  change fwdDiff a q (x+y)-fwdDiff a q x =
    fwdDiff a q (0+y)-fwdDiff a q 0 at b
  rw [zero_add] at b
  rw [← b]
  abel

theorem step {q : Address n r → ZMod n} (u : Degree 2 q) (i : Fin r) (x : Address n r) :
    fwdDiff (axis i) q x = fwdDiff (axis i) q 0 +
      ∑ j, x j * (fwdDiff (axis i) q (axis j)-fwdDiff (axis i) q 0) := by
  let f := fwdDiff (axis i) q
  let g := AddMonoidHom.mk' (fun y => f y - f 0) (affine_diff u (axis i) f rfl)
  have b := expand g x
  change f x = f 0 + ∑ j, x j * (f (axis j)-f 0)
  change f x-f 0 = ∑ j, x j * (f (axis j)-f 0) at b
  rw [← b]
  abel

end QIso.Correct


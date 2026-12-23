import Quasigroup.SpecialRows

/-! Commuting against a shear whose axis is fixed can change only that row. All fields, including characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Special
open Matrix BlockTest BlockTest.Standard Subgroup
attribute [local instance] naturalAction
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
  {i j k l : I} {M : Subgroup (SpecialLinearGroup I K)}
  {x y : SpecialLinearGroup I K}

theorem preserves (ij : i ≠ j) (a : K) {v : I → K} (h : v j = 0) :
    move K ij a • v = v := by
  rw [action,h,mul_zero,Pi.single_zero,add_zero]

theorem single_fixed (ij : i ≠ j) (a : K) :
    move K ij a • axis K i = axis K i :=
  preserves ij a (by simp [axis,ij.symm])

theorem both {v : I → K} (a : x • v = v) (b : y • v = v) : ⁅x,y⁆ • v = v := by
  rw [commutatorElement_def,MulAction.mul_smul,MulAction.mul_smul,MulAction.mul_smul,
    inv_smul_eq_iff.mpr b.symm,inv_smul_eq_iff.mpr a.symm,b,a]

theorem difference (fix : x • axis K i = axis K i) (ij : i ≠ j) (a : K) (v : I → K) :
    x • (move K ij a • v) = x • v + (a*v j) • axis K i := by
  rw [action,smul_add,on_line,fix]

theorem row_of_fixed (fix : x • axis K i = axis K i) (ij : i ≠ j) (a : K) :
    Row i ⁅x,move K ij a⁆ := by
  intro v k ki
  let y := move K ij a
  let w := x⁻¹ • (y⁻¹ • v)
  have hw : y • (x • w) = v := by simp [w]
  have hv : ⁅x,y⁆ • v = x • (y • w) := by
    simp only [commutatorElement_def,MulAction.mul_smul,w]
  change (⁅x,y⁆ • v) k = v k
  rw [hv,difference fix ij a w,Pi.add_apply,Pi.smul_apply]
  have e := congrFun hw k
  rw [action,Pi.add_apply,Pi.single_eq_of_ne ki,add_zero] at e
  simp [axis,ki,e]

end QIso.Special


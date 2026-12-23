import Quasigroup.SpecialFixed

/-! A commutator with an elementary generator fixes a conjugate of a coordinate vector. Two spare coordinates suffice. -/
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

variable (big : 5 ≤ Fintype.card I) [nM : M.Normal] (proper : M ≠ ⊤)

theorem stationary (x : SpecialLinearGroup I K) (ij : i ≠ j) (a : K) (v : I → K)
    (u : v j = 0) (w : (x⁻¹ • v) j = 0) : ⁅x,move K ij a⁆ • v = v := by
  rw [commutatorElement_def,MulAction.mul_smul,MulAction.mul_smul,MulAction.mul_smul,
    inv_smul_eq_iff.mpr (preserves ij a u).symm,preserves ij a w,smul_inv_smul]

include big in
theorem plane (x : SpecialLinearGroup I K) (ij : i ≠ j) (a : K) :
    ∃ (y : SpecialLinearGroup I K) (k : I),
      ⁅x,move K ij a⁆ • (y • axis K k) = y • axis K k := by
  obtain ⟨k,ki,kj,_⟩ := Coefficient.pick4 big i j i j
  obtain ⟨l,li,lj,lk,_⟩ := Coefficient.pick4 big i j k i
  by_cases h : (x⁻¹ • axis K k) j = 0
  · refine ⟨1,k,?_⟩
    rw [one_smul]
    exact stationary x ij a _ (by simp [axis,kj.symm]) h
  let c := -(x⁻¹ • axis K l) j / (x⁻¹ • axis K k) j
  refine ⟨move K lk.symm c,l,stationary x ij a _ ?_ ?_⟩
  · simp [action,axis,kj.symm,lj.symm]
  rw [action,smul_add,on_line,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have e : axis K l l = 1 := by simp [axis]
  rw [e,mul_one,show c = _ from rfl,div_mul_cancel₀ _ h,add_neg_cancel]

end QIso.Special


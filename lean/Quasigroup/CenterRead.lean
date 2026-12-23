import Quasigroup.SimpleBlock

/-! A field-valued point restricts to a linear functional on the
Frobenius fixed space. Its value is in the small field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralSplit
open Module CommutativeScan
universe u v w t
variable (F : Type u) [Field F] [Finite F] {C : Type v} [CommRing C] [Algebra F C]

abbrev fixed (F C : Type*) [Field F] [Finite F] [CommRing C] [Algebra F C] :=
  LinearMap.ker (power F C - LinearMap.id)

theorem mem (x : C) : x ∈ fixed F C ↔ x^(Nat.card F) = x := by
  rw [fixed,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,raised]

variable {K : Type w} [Field K] (π : C →+* K)

abbrev base := π.comp (algebraMap F C)

theorem reads (x : fixed F C) : ∃ c : F, base F π c = π x.val := by
  letI := (base F π).toAlgebra
  have h : power F K (π x.val) = π x.val := by
    rw [raised,← map_pow,(mem F x.val).mp x.property]
  obtain ⟨c,hc⟩ := product _ h
  rw [isUnit_iff_ne_zero,not_not,sub_eq_zero] at hc
  exact ⟨c,hc.symm⟩

def label : fixed F C →ₗ[F] F where
  toFun x := (reads F π x).choose
  map_add' x y := by
    apply (base F π).injective
    rw [map_add,(reads F π x).choose_spec,(reads F π y).choose_spec,(reads F π (x+y)).choose_spec]
    exact map_add π _ _
  map_smul' c x := by
    apply (base F π).injective
    rw [(reads F π (c • x)).choose_spec,RingHom.id_apply,smul_eq_mul,map_mul,
      (reads F π x).choose_spec]
    change π (c • x.val) = π (algebraMap F C c)*π x.val
    rw [Algebra.smul_def,map_mul]

theorem eval (x : fixed F C) : π x.val = base F π (label F π x) := (reads F π x).choose_spec.symm

def mark (x : fixed F C) (c : F) : C :=
  1 - (x.val - algebraMap F C c) ^ (Nat.card F-1)

theorem indicator (x : fixed F C) (c : F) : π (mark F x c) = if label F π x = c then 1 else 0 := by
  rw [mark,map_sub,map_one,map_pow,map_sub,eval]
  change 1 - (base F π _ - base F π c)^_ = _
  rw [← map_sub,← map_pow]
  split
  · rename_i h
    have lt := Finite.one_lt_card (α := F)
    rw [h,sub_self,zero_pow (by omega : Nat.card F-1 ≠ 0),map_zero,sub_zero]
  rename_i h
  letI := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card,FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr h),
    map_one,sub_self]

end QIso.CentralSplit

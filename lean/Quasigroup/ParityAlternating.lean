import Quasigroup.ParityRestriction

/-! Cutting by the orthogonal hyperplane of a nonradical vector drops
the rank by exactly two. This proof works over any field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parity
open Module Submodule
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {D E T : Submodule K V} {B : V →ₗ[K] Dual K V} {x y : V}

variable (alt : ∀ x, B x x = 0)
include alt

theorem opposite (x y : V) : B x y + B y x = 0 := by
  have e := alt (x+y)
  rw [map_add B,LinearMap.add_apply,map_add,map_add,alt,alt,zero_add,add_zero] at e
  exact e

variable [FiniteDimensional K V]

theorem cut_kernel (h : B x ≠ 0) :
    let H := LinearMap.ker (B x)
    (LinearMap.ker (cut H B)).map H.subtype = LinearMap.ker B ⊔ span K {x} := by
  intro H
  have k : LinearMap.ker B ≤ H := by
    intro y m
    have e := opposite alt x y
    rw [LinearMap.mem_ker.mp m,LinearMap.zero_apply,add_zero] at e
    exact e
  ext y
  rw [cut_test,show H.dualAnnihilator = _ from linear_ker h]
  constructor
  · rintro ⟨_,a⟩
    obtain ⟨c,e⟩ := mem_span_singleton.mp a
    refine mem_sup.mpr ⟨y-c • x,?_,_,mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker,map_sub,map_smul,e,sub_self]
  rintro m
  obtain ⟨z,hz,w,hw,rfl⟩ := mem_sup.mp m
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
  refine ⟨H.add_mem (k hz) (H.smul_mem c (alt x)),?_⟩
  rw [map_add,LinearMap.mem_ker.mp hz,zero_add,map_smul]
  exact mem_span_singleton.mpr ⟨c,rfl⟩

theorem even : ∃ m : ℕ, finrank K V = finrank K (LinearMap.ker B) + m + m := by
  generalize e : finrank K V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases z : B = 0
    · exact ⟨0,by rw [LinearMap.ker_eq_top.mpr z,finrank_top,e,add_zero,add_zero]⟩
    obtain ⟨x,hx⟩ : ∃ x, B x ≠ 0 := by
      by_contra! m
      exact z (LinearMap.ext fun x => m x)
    let H := LinearMap.ker (B x)
    have hd : finrank K H + 1 = n := (Dual.finrank_ker_add_one_of_ne_zero hx).trans e
    have ht := congrArg (fun D : Submodule K V => finrank K D) (cut_kernel alt hx)
    dsimp only at ht
    rw [finrank_map_subtype_eq,adjoin (D := LinearMap.ker B) (x := x) hx] at ht
    have a : ∀ u : H, cut H B u u = 0 := fun u => alt u.val
    obtain ⟨m,l⟩ := ih (finrank K H) (by omega) a rfl
    change finrank K (LinearMap.ker (cut H B)) = _ at ht
    exact ⟨m+1,by omega⟩

end QIso.Parity

import Supplement.Recognition.LinearShear

/-!
# Counting graphs of maps to a complement

All graphs are distinct translates under the derived group. Thus an
intermediate-dimensional subspace has strictly more translates than
there are projective points.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {U W : Submodule K V}

def translation (h : IsCompl U W) (f : U →ₗ[K] W) : V ≃ₗ[K] V where
  toFun x := x + (f (U.linearProjOfIsCompl W h x)).val
  invFun x := x - (f (U.linearProjOfIsCompl W h x)).val
  left_inv x := by
    dsimp only
    rw [map_add,linearProjOfIsCompl_apply_right,add_zero,add_sub_cancel_right]
  right_inv x := by
    dsimp only
    rw [map_sub,linearProjOfIsCompl_apply_right,sub_zero,sub_add_cancel]
  map_add' x y := by rw [map_add,map_add,coe_add]; abel
  map_smul' a x := by rw [map_smul,map_smul,smul_add]; rfl

theorem distinct_graphs {A : Subgroup (Special K V)} (s : Preserves A U)
    (h : IsCompl U W) {f k : U →ₗ[K] W} {a b : Special K V}
    (af : a.val = translation h f) (bk : b.val = translation h k)
    (eq : (a : Special K V ⧸ A) = b) : f = k := by
  apply LinearMap.ext
  intro x
  have m : a.val.symm (b.val x.val) ∈ U := s _ (QuotientGroup.eq.mp eq) _ x.property
  rw [af,bk] at m
  let r := U.linearProjOfIsCompl W h
  change x.val + (k (r x.val)).val - (f (r (x.val + (k (r x.val)).val))).val ∈ U at m
  unfold r at m
  rw [map_add,linearProjOfIsCompl_apply_right,add_zero,linearProjOfIsCompl_apply_left,
    add_sub_assoc] at m
  have u := U.sub_mem m x.property
  rw [add_sub_cancel_left] at u
  have t := Submodule.disjoint_def.mp h.disjoint _ u (W.sub_mem (k x).property (f x).property)
  exact Subtype.ext (sub_eq_zero.mp t).symm

variable [Finite K] [Finite V] (p : ℕ) [Fact p.Prime] [CharP K p] (hi : 35 < finrank K V)
include p hi

theorem graph_bound {A : Subgroup (Special K V)} (s : Preserves A U)
    (h : IsCompl U W) :
    Nat.card K ^ (finrank K U * finrank K W) ≤ A.index := by
  letI := Implementer.finiteLinear K V
  letI : FiniteDimensional K U := Module.Finite.of_finite
  letI : FiniteDimensional K W := Module.Finite.of_finite
  have ok (f : U →ₗ[K] W) : translation h f ∈ Special K V := by
    apply of_drop p hi (U := W)
    · intro x
      change x + (f (U.linearProjOfIsCompl W h x)).val - x ∈ W
      rw [add_sub_cancel_left]
      exact Subtype.property _
    intro x m
    change x + (f (U.linearProjOfIsCompl W h x)).val = x
    rw [linearProjOfIsCompl_apply_right' h x m,map_zero,coe_zero,add_zero]
  let j (f : U →ₗ[K] W) : Special K V ⧸ A := QuotientGroup.mk (⟨translation h f,ok f⟩ : Special K V)
  have inj : Function.Injective j := fun _ _ t => distinct_graphs s h rfl rfl t
  have b := Nat.card_le_card_of_injective j inj
  rw [Module.natCard_eq_pow_finrank (K := K) (V := U →ₗ[K] W),
    finrank_linearMap K K U W,←Subgroup.index_eq_card] at b
  exact b

theorem graph_large {A : Subgroup (Special K V)} (s : Preserves A U)
    (low : 1 < finrank K U) (up : finrank K U + 1 < finrank K V) : Nat.card V < A.index := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  obtain ⟨W,h⟩ := U.exists_isCompl
  have e := Submodule.finrank_add_eq_of_isCompl h
  have l : finrank K V < finrank K U * finrank K W := by
    have a : 2 ≤ finrank K W := by omega
    have t : 2 ≤ finrank K U := low
    have b := Nat.mul_le_mul_right (finrank K W) t
    have v := Nat.mul_le_mul (Nat.le_refl (finrank K U - 2)) a
    rw [Nat.sub_mul,Nat.sub_mul] at v
    omega
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V)]
  exact (Nat.pow_lt_pow_right Finite.one_lt_card l).trans_le (graph_bound p hi s h)

end QIso.Supplement.Recognition

import Quasigroup.RetainedSpace

/-! All special linear transformations of the retained coordinates
occur with trivial action on the common complement. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallIndex
open BlockTest BlockTest.Standard Module LinearMap
universe u v w t
variable {K : Type u} [Field K] {E : Fin 3 → Type w}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {G : Type t} [Group G] [DistribMulAction G (Blocks E)] {i j k : Fin 3}
    {R : Roots K E G} {P : Subgroup G}

variable [∀ i, FiniteDimensional K (E i)] {U W : ∀ i, Submodule K (E i)} {r : ℕ}

namespace Retained
variable (h : Retained R P U W r)

attribute [local instance] Standard.action
local instance : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a = b)

def liftable : Subgroup (GroupOf K (indices U)) where
  carrier := {g | ∃ a ∈ P, ∀ x y, a • h.place (x,y) = h.place (g • x,y)}
  one_mem' := ⟨1,P.one_mem,fun x y => by rw [one_smul,one_smul]⟩
  mul_mem' := by
    rintro g f ⟨a,ha,e⟩ ⟨b,hb,k⟩
    exact ⟨_,P.mul_mem ha hb,fun x y => by rw [mul_smul,mul_smul,k,e]⟩
  inv_mem' := by
    rintro g ⟨a,ha,e⟩
    refine ⟨a⁻¹,P.inv_mem ha,fun x y => ?_⟩
    rw [inv_smul_eq_iff,e,smul_inv_smul]

variable (p : ℕ) [Fact p.Prime] [ch : CharP K p] (room : ∀ i, 8*r < finrank K (E i))

include h room in
theorem left_pos (i : Fin 3) : 0 < finrank K (U i) := by
  have a := Submodule.finrank_add_eq_of_isCompl (h.split i)
  have b := h.loss i
  have c := room i
  omega

include ch room
theorem all_lift : h.liftable = ⊤ := by
  letI ne (i : Fin 3) : Nonempty (indices U i) := ⟨⟨0,h.left_pos room i⟩⟩
  have other (i : Fin 3) : ∃ j, j ≠ i := by
    obtain ⟨j,_,a⟩ := third i i
    exact ⟨j,a⟩
  apply (roots p K (indices U) other).gen
  intro i j ij z
  refine ⟨_,h.extend_mem z ij,?_⟩
  intro x y
  rw [h.extend_act]
  exact congrArg (fun v => h.place (v,y)) (shear_act z p ij x).symm

theorem small_group (g : GroupOf K (indices U)) :
    ∃ a ∈ P, ∀ x y, a • h.place (x,y) = h.place (g • x,y) := by
  exact (show g ∈ h.liftable by rw [h.all_lift p room]; exact Subgroup.mem_top _)

omit ch room in
include h in
theorem total_loss : finrank K (rest W) ≤ 24*r := by
  unfold rest
  rw [finrank_pi_fintype]
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.loss i)
  apply e.trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [←mul_assoc]
  exact le_rfl

end Retained
end QIso.SmallIndex

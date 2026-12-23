import Supplement.CentralLift

/-!
# The derived group of a group with commuting conjugate copies

A commutator of two generators can be written as a commutator of
two elements of the derived subgroup by cancelling two conjugate copies.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Subgroup Separation
universe u
variable {G : Type u} [Group G]

theorem omit_right_factor (x y z : G) (h : Commute z y) : ⁅x*z,y⁆ = ⁅x,y⁆ := by
  rw [commutatorElement_def,commutatorElement_def,mul_assoc x z y,h.eq]
  group

theorem omit_left_factor (x y z : G) (h : Commute z x) : ⁅x,y*z⁆ = ⁅x,y⁆ := by
  rw [←commutatorElement_inv,omit_right_factor y x z h,commutatorElement_inv]

theorem commutator_from_copies (x y a b : G)
    (h : Commute (a*x*a⁻¹) y) (k : Commute (b*y*b⁻¹) x)
    (t : Commute (b*y*b⁻¹) (a*x*a⁻¹)) :
    ⁅x,y⁆ ∈ ⁅_root_.commutator G,_root_.commutator G⁆ := by
  have e : ⁅x,a⁆ = x * (a*x*a⁻¹)⁻¹ := by rw [commutatorElement_def]; group
  have f : ⁅y,b⁆ = y * (b*y*b⁻¹)⁻¹ := by rw [commutatorElement_def]; group
  have eq : ⁅⁅x,a⁆,⁅y,b⁆⁆ = ⁅x,y⁆ := by
    rw [e,f,omit_right_factor _ _ _ (h.inv_left.mul_right t.symm.inv_left.inv_right),
      omit_left_factor _ _ _ k.inv_left]
  rw [←eq]
  exact commutator_mem_commutator
    (commutator_mem_commutator (mem_top x) (mem_top a))
    (commutator_mem_commutator (mem_top y) (mem_top b))

theorem perfect_derived {s : Set G} (gen : Subgroup.closure s = ⊤)
    (pairs : ∀ x ∈ s, ∀ y ∈ s, ⁅x,y⁆ ∈ ⁅_root_.commutator G,_root_.commutator G⁆) :
    Perfect (_root_.commutator G) := by
  let D : Subgroup G := ⁅_root_.commutator G,_root_.commutator G⁆
  let π := QuotientGroup.mk' D
  have test (x y : G) : ⁅x,y⁆ ∈ D ↔ Commute (π x) (π y) := by
    rw [commute_iff_eq,←commutatorElement_eq_one_iff_mul_comm,←map_commutatorElement,
      ←MonoidHom.mem_ker,show π.ker = D from QuotientGroup.ker_mk' D]
  refine le_antisymm (commutator_le_self _) (commutator_le.mpr ?_)
  intro x hx y hy
  rw [←gen] at hx hy
  apply (test x y).mpr
  induction hx,hy using Subgroup.closure_induction₂ with
  | mem x y hx hy => exact (test x y).mp (pairs x hx y hy)
  | one_left => rw [map_one]; exact Commute.one_left _
  | one_right => rw [map_one]; exact Commute.one_right _
  | mul_left _ _ _ _ _ _ a b => rw [map_mul]; exact a.mul_left b
  | mul_right _ _ _ _ _ _ a b => rw [map_mul]; exact a.mul_right b
  | inv_left _ _ _ _ a => rw [map_inv]; exact a.inv_left
  | inv_right _ _ _ _ a => rw [map_inv]; exact a.inv_right

theorem perfect_subgroup {H : Subgroup G} (h : Perfect H) : Perfect (⊤ : Subgroup H) := by
  apply Subgroup.map_injective H.subtype_injective
  rw [map_commutator,←MonoidHom.range_eq_map,H.range_subtype]
  exact h

theorem perfect_derived_subgroup (H : Subgroup G) (h : Perfect (_root_.commutator H)) :
    Perfect (⊤ : Subgroup (⁅H,H⁆ : Subgroup G)) := by
  apply perfect_subgroup
  have e := h.image H.subtype
  change Perfect ((⁅(⊤ : Subgroup H),⊤⁆ : Subgroup H).map H.subtype) at e
  rwa [map_commutator,←MonoidHom.range_eq_map,H.range_subtype] at e

end QIso.Supplement

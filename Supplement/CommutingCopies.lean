import Supplement.CentralLift

/-!
# The derived group of a group with commuting conjugate copies

A commuting copy of the second entry suffices once the first entry
lies in the derived group. We use this observation along a product
of conjugations, passing through the quotient by the second derived group.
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

theorem commutator_with_copy {x : G} (d : x ∈ _root_.commutator G)
    (y b : G) (k : Commute (b*y*b⁻¹) x) :
    ⁅x,y⁆ ∈ ⁅_root_.commutator G,_root_.commutator G⁆ := by
  have f : ⁅y,b⁆ = y * (b*y*b⁻¹)⁻¹ := by rw [commutatorElement_def]; group
  have e : ⁅x,⁅y,b⁆⁆ = ⁅x,y⁆ := by rw [f,omit_left_factor _ _ _ k.inv_left]
  rw [←e]
  exact commutator_mem_commutator d (commutator_mem_commutator (mem_top y) (mem_top b))

theorem derived_test (x y : G) :
    ⁅x,y⁆ ∈ ⁅_root_.commutator G,_root_.commutator G⁆ ↔
      let π := QuotientGroup.mk' ⁅_root_.commutator G,_root_.commutator G⁆
      Commute (π x) (π y) := by
  dsimp only
  rw [commute_iff_eq,←commutatorElement_eq_one_iff_mul_comm,←map_commutatorElement,
    ←MonoidHom.mem_ker,QuotientGroup.ker_mk']

theorem commutator_along_steps {s : Set G} (y : G)
    (k : ∀ a ∈ s, ∀ x : G, ⁅⁅a,x⁆,y⁆ ∈ ⁅_root_.commutator G,_root_.commutator G⁆)
    {a : G} (ha : a ∈ Subgroup.closure s) (x : G) (h : Commute (a*x*a⁻¹) y) :
    ⁅x,y⁆ ∈ ⁅_root_.commutator G,_root_.commutator G⁆ := by
  let π := QuotientGroup.mk' ⁅_root_.commutator G,_root_.commutator G⁆
  have keep : ∀ z : G, Commute (π (a*z*a⁻¹)) (π y) ↔ Commute (π z) (π y) := by
    clear h
    induction ha using Subgroup.closure_induction with
    | mem b hb =>
      intro z
      have m : Commute (π ⁅b,z⁆) (π y) := (derived_test _ _).mp (k _ hb z)
      rw [show b*z*b⁻¹ = ⁅b,z⁆ * z by rw [commutatorElement_def]; group,map_mul]
      refine ⟨fun t => ?_,fun t => m.mul_left t⟩
      have e := m.inv_left.mul_left t
      rwa [inv_mul_cancel_left] at e
    | one => intro z; simp
    | mul b c _ _ hb hc =>
      intro z
      rw [show b*c*z*(b*c)⁻¹ = b*(c*z*c⁻¹)*b⁻¹ by group,hb,hc]
    | inv b _ hb =>
      intro z
      have q := (hb (b⁻¹*z*b⁻¹⁻¹)).symm
      rwa [show b*(b⁻¹*z*b⁻¹⁻¹)*b⁻¹ = z by group] at q
  exact (derived_test _ _).mpr ((keep x).mp (h.map π))

theorem perfect_derived {s : Set G} (gen : Subgroup.closure s = ⊤)
    (pairs : ∀ x ∈ s, ∀ y ∈ s, ⁅x,y⁆ ∈ ⁅_root_.commutator G,_root_.commutator G⁆) :
    Perfect (_root_.commutator G) := by
  let D : Subgroup G := ⁅_root_.commutator G,_root_.commutator G⁆
  let π := QuotientGroup.mk' D
  refine le_antisymm (commutator_le_self _) (commutator_le.mpr ?_)
  intro x hx y hy
  rw [←gen] at hx hy
  apply (derived_test x y).mpr
  change Commute (π x) (π y)
  induction hx,hy using Subgroup.closure_induction₂ with
  | mem x y hx hy => exact (derived_test x y).mp (pairs x hx y hy)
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

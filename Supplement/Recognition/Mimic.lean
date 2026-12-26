import Supplement.Recognition.Singular

/-!
# Matching three vectors inside the derived group

Cancel a conjugate of a small generator whose displacement is
perpendicular to the three inputs. Closure then handles every isometry.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

abbrev Derived (O : Model K V) := (⁅fullGroup O,fullGroup O⁆ : Subgroup (V ≃ₗ[K] V))

theorem inside (O : Model K V) : Derived O ≤ fullGroup O :=
  Subgroup.commutator_le.mpr fun _ a _ b =>
    (fullGroup O).mul_mem ((fullGroup O).mul_mem ((fullGroup O).mul_mem a b)
      ((fullGroup O).inv_mem a)) ((fullGroup O).inv_mem b)

variable [Finite K] [Finite V] (O : Model K V) (hi : 35 < finrank K V)
include hi

theorem cancel_copy (g : fullGroup O) (m : Small g.val) {U : Submodule K V}
    (d : finrank K U ≤ 12) : ∃ t : Derived O, ∀ x ∈ U, t.val x = g.val x := by
  obtain ⟨u,v,s⟩ := m
  obtain ⟨e,he,hu,hv⟩ := relocate_two O hi d u v
  let a : fullGroup O := ⟨e,he⟩
  let c := a*g*a⁻¹
  have p := plane_image s a (W := perp O.B U) hu hv
  have eq : ⁅g.val,e⁆ = g.val*c.val⁻¹ := by
    change ⁅g.val,e⁆ = g.val*(e*g.val*e⁻¹)⁻¹
    rw [commutatorElement_def]
    group
  refine ⟨⟨_,Subgroup.commutator_mem_commutator g.property he⟩,fun x hx => ?_⟩
  have f : c.val.symm x = x := c.val.symm_apply_eq.mpr
    (fixed_of_orth c.property x (fun y => p y x hx)).symm
  change ⁅g.val,e⁆ x = _
  rw [eq]
  exact congrArg g.val f

theorem mimic (g : fullGroup O) (x y z : V) :
    ∃ t : Derived O, t.val x = g.val x ∧ t.val y = g.val y ∧ t.val z = g.val z := by
  have m : g ∈ Subgroup.closure (smallSet O) := by rw [generates]; trivial
  induction m using Subgroup.closure_induction generalizing x y z with
  | mem g h =>
    let W := plane K x y
    have d : finrank K (W ⊔ K ∙ z : Submodule K V) ≤ 12 :=
      (grow W z).trans (by have : finrank K W ≤ 2 := plane_size K x y; omega)
    obtain ⟨t,k⟩ := cancel_copy O hi g h d
    exact ⟨t,k _ (Submodule.mem_sup_left (Submodule.mem_sup_left (mem_span_singleton_self _))),
      k _ (Submodule.mem_sup_left (Submodule.mem_sup_right (mem_span_singleton_self _))),
      k _ (Submodule.mem_sup_right (mem_span_singleton_self _))⟩
  | one => exact ⟨1,rfl,rfl,rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨s,sx,sy,sz⟩ := hb x y z
    obtain ⟨t,tx,ty,tz⟩ := ha (b.val x) (b.val y) (b.val z)
    exact ⟨t*s,(congrArg t.val sx).trans tx,(congrArg t.val sy).trans ty,
      (congrArg t.val sz).trans tz⟩
  | inv a _ ha =>
    obtain ⟨t,hx,hy,hz⟩ := ha (a.val.symm x) (a.val.symm y) (a.val.symm z)
    rw [a.val.apply_symm_apply] at hx hy hz
    exact ⟨t⁻¹,t.val.symm_apply_eq.mpr hx.symm,t.val.symm_apply_eq.mpr hy.symm,
      t.val.symm_apply_eq.mpr hz.symm⟩

end QIso.Supplement.Recognition

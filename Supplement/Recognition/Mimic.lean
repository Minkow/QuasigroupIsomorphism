import Supplement.Recognition.Singular

/-!
# Matching a short tuple inside the derived group

Cancel a conjugate of a small generator whose displacement is
perpendicular to the inputs. Closure then handles every isometry.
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

theorem cancel_supported (O : Model K V) (g : fullGroup O) {U : Submodule K V}
    {u v : V} (s : ∀ z, delta g.val z ∈ plane K u v) {e : V ≃ₗ[K] V} (he : e ∈ fullGroup O)
    (hu : e u ∈ perp O.B U) (hv : e v ∈ perp O.B U) :
    ∃ t : Derived O, ∀ x ∈ U, t.val x = g.val x := by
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

variable [Finite K] [Finite V] (O : Model K V) (hi : 9 ≤ finrank K V)
include hi

theorem cancel_copy (g : fullGroup O) (m : Small g.val) {U : Submodule K V}
    (d : 2 * finrank K U + 5 ≤ finrank K V) : ∃ t : Derived O, ∀ x ∈ U, t.val x = g.val x := by
  obtain ⟨u,v,s⟩ := m
  obtain ⟨e,he,hu,hv⟩ := relocate_two O hi d u v
  exact cancel_supported O g s he hu hv

theorem cancel_line (g : fullGroup O) {U : Submodule K V} (d : finrank K U ≤ 3)
    {z : V} (n : z ≠ 0) (s : ∀ t, g.val t - t ∈ (K ∙ z : Submodule K V)) :
    ∃ t : Derived O, ∀ x ∈ U, t.val x = g.val x := by
  obtain ⟨w,nw,b,q,k⟩ := realize O hi U d z 0
  obtain ⟨a,_,e⟩ := match_fixed O hi (w := 0) (x := z) (y := w)
    (by rwa [span_zero_singleton,mem_bot])
    (by rw [span_zero_singleton,mem_bot]; exact fun t => nw (t ▸ U.zero_mem)) b q (by simp)
  apply cancel_supported O g (u := z) (v := 0)
    (fun t => Submodule.mem_sup_left (s t)) a.property
  · rw [e]
    exact fun t m => k t m
  rw [map_zero]
  exact Submodule.zero_mem _

omit [Finite K] [Finite V] hi in
theorem mimic_closure {k : ℕ} (S : Set (fullGroup O))
    (l : ∀ g ∈ S, ∀ U : Submodule K V, finrank K U ≤ k →
      ∃ t : Derived O, ∀ x ∈ U, t.val x = g.val x)
    {g : fullGroup O} (m : g ∈ Subgroup.closure S) (x : Fin k → V) :
    ∃ t : Derived O, ∀ i, t.val (x i) = g.val (x i) := by
  induction m using Subgroup.closure_induction generalizing x with
  | mem g h =>
    let U := Submodule.span K (Set.range x)
    have a : finrank K U ≤ k := (finrank_range_le_card (R := K) x).trans_eq (Fintype.card_fin k)
    obtain ⟨t,l⟩ := l g h U a
    exact ⟨t,fun i => l _ (Submodule.subset_span ⟨i,rfl⟩)⟩
  | one => exact ⟨1,fun i => rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨s,p⟩ := hb x
    obtain ⟨t,q⟩ := ha (fun i => b.val (x i))
    exact ⟨t*s,fun i => (congrArg t.val (p i)).trans (q i)⟩
  | inv a _ ha =>
    obtain ⟨t,p⟩ := ha (fun i => a.val.symm (x i))
    refine ⟨t⁻¹,fun i => t.val.symm_apply_eq.mpr ?_⟩
    exact ((p i).trans (a.val.apply_symm_apply _)).symm

theorem mimic_tuple {k : ℕ} (d : 2*k+5 ≤ finrank K V) (g : fullGroup O) (x : Fin k → V) :
    ∃ t : Derived O, ∀ i, t.val (x i) = g.val (x i) := by
  exact mimic_closure O (smallSet O) (fun g h U a => cancel_copy O hi g h (U := U) (by omega))
    (g := g) (by rw [generates]; trivial) x

theorem mimic_two (g : fullGroup O) (x y : V) :
    ∃ t : Derived O, t.val x = g.val x ∧ t.val y = g.val y := by
  obtain ⟨t,e⟩ := mimic_tuple O hi (k := 2) (by omega) g ![x,y]
  exact ⟨t,e 0,e 1⟩

theorem mimic_steps {g : fullGroup O} (m : g ∈ steps O) (x y z : V) :
    ∃ t : Derived O, t.val x = g.val x ∧ t.val y = g.val y ∧ t.val z = g.val z := by
  have l (a : fullGroup O) (s : Step O a) (U : Submodule K V) (d : finrank K U ≤ 3) :
      ∃ t : Derived O, ∀ x ∈ U, t.val x = a.val x := by
    obtain ⟨u,f⟩ := s
    by_cases h : u = 0
    · subst u
      refine ⟨1,fun w _ => ?_⟩
      have t := f w
      rw [span_zero_singleton,mem_bot,sub_eq_zero] at t
      exact t.symm
    exact cancel_line O hi a d h f
  obtain ⟨t,e⟩ := mimic_closure O {a | Step O a} (k := 3) l m ![x,y,z]
  exact ⟨t,e 0,e 1,e 2⟩

end QIso.Supplement.Recognition

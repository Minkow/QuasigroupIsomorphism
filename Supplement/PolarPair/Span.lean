import Supplement.PolarPair.Relabel

/-!
# Spanning the perpendicular hyperplane

The chart leaves at most four coordinates outside the split part.
Zero padding lets the generator construction use the same four
positions for every possible residual dimension.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim Hyperbolic
variable {n : ℕ} (C : Chart O n) {i j : Fin n}

theorem padding (few : finrank K C.W ≤ 4) :
    ∃ b : Fin 4 → C.W, ∀ U : Submodule K V, (∀ i, tail C (b i) ∈ U) → ∀ u, tail C u ∈ U := by
  letI : FiniteDimensional K C.W := Module.Finite.of_finite
  let r := finBasis K C.W
  let b (i : Fin 4) := if t : i.val < finrank K C.W then r ⟨i.val,t⟩ else 0
  refine ⟨b,fun U p u => ?_⟩
  rw [←r.sum_repr u,map_sum]
  apply U.sum_mem
  intro i _
  rw [map_smul]
  have e : b (i.castLE few) = r i := dif_pos i.isLt
  rw [←e]
  exact U.smul_mem _ (p _)

theorem front_mem {U : Submodule K V} (e : ∀ i, E C i ∈ U) (f : ∀ i, F C i ∈ U)
    (v : Parabolic.V (Fin n) K) : front C v ∈ U := by
  let p := (front C).comp (LinearMap.inl K (Fin n → K) (Fin n → K))
  let q := (front C).comp (LinearMap.inr K (Fin n → K) (Fin n → K))
  have l : front C v = p v.1 + q v.2 := by
    change _ = front C (v.1,0) + front C (0,v.2)
    rw [←map_add,Prod.mk_add_mk,add_zero,zero_add]
  rw [l,←Finset.univ_sum_single v.1,←Finset.univ_sum_single v.2,map_sum,map_sum]
  apply U.add_mem
  · apply U.sum_mem
    intro i _
    change front C (high (Pi.single i (v.1 i))) ∈ _
    rw [high_single,map_smul]
    exact U.smul_mem _ (e i)
  apply U.sum_mem
  intro i _
  have t : Pi.single i (v.2 i) = v.2 i • (Pi.single i 1 : Fin n → K) := by
    convert Pi.single_smul' i (v.2 i) (1 : K) using 2
    simp
  rw [t,map_smul]
  exact U.smul_mem _ (f i)

theorem all_mem {U : Submodule K V} (e : ∀ i, E C i ∈ U) (f : ∀ i, F C i ∈ U)
    (r : ∀ w, tail C w ∈ U) (v : V) : v ∈ U := by
  have t : v = front C (coord C v).1 + tail C (coord C v).2 := by
    apply (coord C).injective
    rw [map_add,front_entry,tail_entry,Prod.mk_add_mk,add_zero,zero_add]
  rw [t]
  exact U.add_mem (front_mem C e f _) (r _)

theorem perpendicular (i : Fin n) (e : ∀ j, E C j ∈ growth H (singE C i))
    (f : ∀ j, i ≠ j → F C j ∈ growth H (singE C i))
    (r : ∀ w, tail C w ∈ growth H (singE C i)) (v : V) (p : O.B (E C i) v = 0) :
    v ∈ growth H (singE C i) := by
  let U := growth H (singE C i)
  let D := U ⊔ K ∙ F C i
  have left : U ≤ D := le_sup_left
  have a (j : Fin n) : F C j ∈ D := by
    by_cases m : i = j
    · subst j
      exact Submodule.mem_sup_right (mem_span_singleton_self _)
    exact left (f j m)
  obtain ⟨y,b,z,c,t⟩ := Submodule.mem_sup.mp (all_mem C (fun j => left (e j)) a
    (fun w => left (r w)) v)
  obtain ⟨k,rfl⟩ := mem_span_singleton.mp c
  rw [←t,O.B.add,b.1,zero_add,O.B.scale,EF,if_pos rfl] at p
  have q := (mul_eq_zero.mp p).resolve_right (neg_ne_zero.mpr (eta_ne O))
  rwa [←t,q,zero_smul,add_zero]

end QIso.Supplement.PolarPair

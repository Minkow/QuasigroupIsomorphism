import Supplement.PolarPair.Residual

/-!
# Reading two residual vectors from one product

The factors need not commute. On taking the displacement modulo
the positive half, each factor contributes its own linear term.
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

def bundle (a : Fin 2 → V ≃ₗ[K] V) := (List.ofFn a).prod

theorem bundle_mem {a : Fin 2 → V ≃ₗ[K] V} (h : ∀ i, a i ∈ H) : bundle a ∈ H := by
  refine H.list_prod_mem fun g t => ?_
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp t
  exact h i

theorem bundle_fixed {a : Fin 2 → V ≃ₗ[K] V} (h : ∀ i, a i x = x) : bundle a x = x := by
  have l (r : List (V ≃ₗ[K] V)) (u : ∀ g ∈ r, g x = x) : r.prod x = x := by
    induction r with
    | nil => rfl
    | cons g t ih =>
      rw [List.prod_cons]
      change g (t.prod x) = x
      rw [ih (fun b k => u b (List.mem_cons_of_mem _ k)),u g List.mem_cons_self]
  refine l _ (fun g t => ?_)
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp t
  exact h i

variable {C} {s : Fin 2 → Fin n} {b : Fin 2 → C.W} {a : Fin 2 → V ≃ₗ[K] V} {d : Fin 2 → K}
  (l : ∀ i, Slide O (E C (s i)) (tail C (b i)) (d i) (a i))
include l

theorem fixed_E (i : Fin n) : bundle a (E C i) = E C i :=
  bundle_fixed (fun j => (l j).fixes (EE C _ _) (O.B.flip_zero (E_tail C i _)))

theorem fixed_F (i : Fin n) (free : ∀ j, s j ≠ i) : bundle a (F C i) = F C i :=
  bundle_fixed fun j => (l j).fixes (by rw [EF,if_neg (free j)]) (O.B.flip_zero (F_tail C i _))

theorem residual_sum {U : Submodule K V} (p : ∀ i, E C i ∈ U) (v : V) :
    bundle a v - v - ∑ i, O.B (E C (s i)) v • tail C (b i) ∈ U := by
  let val (i : Fin 2) := O.B (E C (s i)) v • tail C (b i)
  have aux (r : List (Fin 2)) :
      (∀ j, O.B (E C j) ((r.map a).prod v) = O.B (E C j) v) ∧
      (r.map a).prod v - v - (r.map val).sum ∈ U := by
    induction r with
    | nil => simp
    | cons i r ih =>
      let w := (r.map a).prod v
      rw [List.map_cons,List.map_cons,List.prod_cons,List.sum_cons]
      change (∀ j, O.B (E C j) (a i w) = _) ∧ a i w - v - (val i + _) ∈ U
      have eq : a i w = w + val i +
          (twist O * O.B (tail C (b i)) w + d i * O.B (E C (s i)) v) • E C (s i) := by
        have t : O.B (E C (s i)) w = O.B (E C (s i)) v := ih.1 _
        rw [l i,step,t,←add_assoc,add_assoc _ (_ • E C (s i)),←add_smul]
      rw [eq]
      constructor
      · intro j
        have t : O.B (E C j) w = O.B (E C j) v := ih.1 j
        unfold val
        rw [O.B.add,O.B.add,O.B.scale,O.B.scale,t,EE,E_tail,mul_zero,mul_zero,add_zero,add_zero]
      let c := twist O * O.B (tail C (b i)) w + d i * O.B (E C (s i)) v
      have t : w - v - (r.map val).sum + c • E C (s i) ∈ U :=
        U.add_mem ih.2 (U.smul_mem c (p _))
      change w + val i + c • E C (s i) - v - (val i + (r.map val).sum) ∈ U
      rwa [show w + val i + c • E C (s i) - v - (val i + (r.map val).sum) =
        w - v - (r.map val).sum + c • E C (s i) by abel]
  have e := (aux (List.ofFn id)).2
  simpa only [List.map_ofFn,Function.comp_id,List.sum_ofFn,bundle,val] using e

theorem read_extra (inj : Function.Injective s) {U : Submodule K V} (p : ∀ i, E C i ∈ U)
    (i : Fin 2) (r : F C (s i) ∈ U) (u : bundle a (F C (s i)) ∈ U) :
    tail C (b i) ∈ U := by
  have h := residual_sum l p (F C (s i))
  rw [Finset.sum_eq_single i,EF,if_pos rfl] at h
  · have t := U.sub_mem (U.sub_mem u r) h
    rw [sub_sub_cancel] at t
    simpa only [inv_smul_smul₀ (neg_ne_zero.mpr (eta_ne O))] using U.smul_mem (-O.s.η)⁻¹ t
  · intro j _ ne
    rw [EF,if_neg (inj.ne ne),zero_smul]
  simp

end QIso.Supplement.PolarPair

import Quasigroup.OrbitCharge

/-!
# Simple products over a soluble kernel (§8)

For each index choose one detecting element and charge its moved points.
The only action bound assumed is the elementary abelian linear estimate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Subgroup Equiv Finset
namespace QIso.Overlap
open Diagonal Axes
universe u v w t
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)]
    [∀ i, Finite (T i)] [Fintype I] [LinearOrder I] {G : Type w} [Group G]
    {α : Type t} [Fintype α] [Nonempty α] {c : ℝ}

theorem missing_image (π : G →* (∀ i, T i)) (onto : Function.Surjective π)
    (nonab : ∀ i, Nonabelian (T i)) (H : Subgroup G) (n : ℕ) (hn : 0 < H.index)
    (cap : H.index ≤ n) : indexSum T (univ.filter fun i => ¬ Contained (H.map π) i) ≤
      2 * Real.logb 2 n := by
  have ix := (Nat.le_of_dvd hn (H.index_map_dvd onto)).trans cap
  have le := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (H.map π).index_ne_zero_of_finite))
    (Nat.cast_le.mpr ix)
  exact (missing (H.map π) nonab).trans (mul_le_mul_of_nonneg_left le (by norm_num))

variable [Finite G] (ρ : G →* Perm α) (π : G →* (∀ i, T i)) [IsSolvable π.ker]

omit [Nonempty α] in
theorem point_cost (onto : Function.Surjective π) (linear : LinearEstimate.{u,v,t} T c)
    (hc : 0 ≤ c) (nonab : ∀ i, Nonabelian (T i)) (g : I → G)
    (det : ∀ i, Detects (line π i) (coord π i) (g i)) (x : α) :
    indexSum T (univ.filter fun i => ρ (g i) x ≠ x) ≤
      (c+2)*Real.logb 2 (Fintype.card α) := by
  let H := fixed ρ x
  let S := univ.filter fun i => ρ (g i) x ≠ x
  let retains := Contained (H.map π)
  have keep := retained_cost ρ π onto linear hc nonab g det x (S.filter retains)
    (fun _ hi => (mem_filter.mp hi).2) (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2)
  have miss := missing_image π onto nonab H _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)
    (fixed_index ρ x)
  have le : S.filter (fun i => ¬ retains i) ⊆ univ.filter (fun i => ¬ retains i) :=
    filter_subset_filter _ (subset_univ S)
  change indexSum T S ≤ _
  rw [indexSum_split S retains,add_mul,← Nat.card_eq_fintype_card]
  exact add_le_add keep ((indexSum_mono le).trans miss)

theorem simple_product (P : Table α) (faithful : Function.Injective ρ)
    (acts : ∀ a, P.Iso P (ρ a)) (onto : Function.Surjective π)
    (linear : LinearEstimate.{u,v,t} T c) (hc : 0 ≤ c)
    (nonab : ∀ i, Nonabelian (T i)) :
    ∑ i, Real.logb 2 (leastIndex (T i)) ≤ (2*c+4)*Real.logb 2 (Fintype.card α) := by
  obtain ⟨g,det⟩ := Axes.choose π onto nonab
  let moves (i : I) := univ.filter fun x : α => ρ (g i) x ≠ x
  have support (i : I) : ∃ x, ∀ y ∉ moves i, P.mul x y ∈ moves i := by
    have moved : ∃ x, ρ (g i) x ≠ x := by
      by_contra! fixed
      have h : g i = 1 := faithful (by rw [map_one]; exact Perm.ext fixed)
      exact (det i).2.1 (by rw [h,map_one])
    obtain ⟨x,hx⟩ := moved
    refine ⟨x,fun y hy => ?_⟩
    have ey : ρ (g i) y = y := by simpa [moves] using hy
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun e => hx ?_⟩
    rw [acts,ey] at e
    exact (P.right y).injective e
  have cost (x : α) :
      (∑ i, if x ∈ moves i then Real.logb 2 (leastIndex (T i)) else 0) ≤
        (c+2)*Real.logb 2 (Fintype.card α) := by
    simpa only [indexSum,sum_filter,moves,mem_filter,mem_univ,true_and] using
      point_cost ρ π onto linear hc nonab g det x
  have nn (i : I) : 0 ≤ Real.logb 2 (leastIndex (T i)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (leastIndex_pos (T i)))
  have h := P.weighted_charge moves _ nn support _ cost
  linarith

end QIso.Overlap

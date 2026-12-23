import Quasigroup.WeightProduct

/-!
# The full §8 weight for a product above a soluble kernel

The conclusion includes multiplicities and alternating degrees. Only
the elementary abelian action bound is an external quantitative input.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset Equiv
namespace QIso.Factors
open Overlap Diagonal
universe u

def ElementaryBound (c : ℝ) :=
  ∀ (E : Type u) [Group E] [Finite E] (p : ℕ), p.Prime →
    (∀ x y : E, x*y = y*x) → (∀ x : E, x^p = 1) →
    ∀ H : Subgroup (MulAut E), omegaSum H ≤ c*Real.logb 2 (Nat.card E)

def IndexBound (c : ℝ) := ∀ (I : Type u) (T : I → Type u) [∀ i, Group (T i)]
  [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)], (∀ i, Nonabelian (T i)) →
    LinearEstimate.{u,u,u} T c

theorem ElementaryBound.index {c : ℝ} (h : ElementaryBound.{u} c) : IndexBound.{u} c :=
  fun _ _ _ _ _ nonab => linear_input h nonab

variable {I : Type u} [Fintype I] {T : I → Type u}
  [∀ i, Group (T i)] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  {G α : Type u} [Group G] [Finite G] [Fintype α] [Nonempty α] {c : ℝ}

namespace Replacement
variable (R : ∀ i, Replacement (T i))

abbrev Index := Σ i, Fin (R i).count
abbrev Family (j : Index R) := (R j.1).B

def inclusion : (∀ j : Index R, Family R j) →* (∀ i, T i) where
  toFun x i := (R i).embed (fun k => x ⟨i,k⟩)
  map_one' := funext fun i => map_one (R i).embed
  map_mul' x y := funext fun i => map_mul (R i).embed (fun k => x ⟨i,k⟩) (fun k => y ⟨i,k⟩)

omit [Fintype I] [∀ i, Finite (T i)] in
theorem injective : Function.Injective (inclusion R) := by
  intro x y e
  funext j
  obtain ⟨i,k⟩ := j
  have he : (fun k => x ⟨i,k⟩) = (fun k => y ⟨i,k⟩) :=
    (R i).faithful (congrFun e i)
  exact congrFun he k

theorem price : omegaSum (∀ i, T i) ≤ 4*∑ j : Index R, Real.logb 2 (leastIndex (Family R j)) := by
  rw [omega_product,Fintype.sum_sigma,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [omega_simple]
  exact (R i).cost

end Replacement

theorem product_weight (P : Table α) (ρ : G →* Perm α) (faithful : Function.Injective ρ)
    (acts : ∀ g, P.Iso P (ρ g)) (π : G →* (∀ i, T i)) (onto : Function.Surjective π)
    [IsSolvable π.ker] (nonab : ∀ i, Nonabelian (T i))
    (linear : IndexBound.{u} c) (hc : 0 ≤ c) :
    omegaSum G ≤ (8*c+16)*Real.logb 2 (Fintype.card α) := by
  let R (i : I) := Classical.choice (replacement_exists (T i) (nonab i))
  let J := Replacement.Index R
  let U := Replacement.Family R
  letI : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  obtain ⟨K,q,full,sol⟩ := preimage_product π onto (Replacement.inclusion R)
    (Replacement.injective R)
  have nna (j : J) : Nonabelian (U j) := (R j.1).nonab
  have lin : LinearEstimate.{u,u,u} U c := linear J U nna
  have h := simple_product (ρ.comp K.subtype) q P (faithful.comp K.subtype_injective)
    (fun g => acts g.val) full lin hc nna
  rw [omega_extension π onto,omega_soluble,zero_add]
  refine (Replacement.price R).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
  exact le_of_eq (by ring)

theorem count_factors (nonab : ∀ i, Nonabelian (T i)) :
    (Fintype.card I : ℝ) ≤ omegaSum (∀ i, T i) := by
  rw [omega_product]
  have h := sum_le_sum (s := univ) (fun i _ => factor_pos (nonab i))
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,omega_simple] using h

end QIso.Factors

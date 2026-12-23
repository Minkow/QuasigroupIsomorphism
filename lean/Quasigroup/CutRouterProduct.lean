import Quasigroup.CutRouterRoots
import Quasigroup.CutRouterTwo
import Quasigroup.LayerModuliBudget

/-! Concatenate the root lists supported on single coordinates. Their total length is linear in the product of vector space sizes, even when the number of factors varies. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CutRouter
open Subgroup Separation Short
universe u v w
variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Group (C i)]
    [DecidableEq ι] {H : ∀ i, Subgroup (C i)} {k : ι → ℕ}
    (T : ∀ i, List (C i))
set_option maxHeartbeats 1130000

def word := (Finset.univ : Finset ι).toList.flatMap
  (fun i => (T i).map (MonoidHom.mulSingle C i))

theorem product (gen : ∀ i, groupOf (T i) = H i) :
    groupOf (word T) = Subgroup.pi Set.univ H := by
  have single (i : ι) : groupOf ((T i).map (MonoidHom.mulSingle C i)) =
      (H i).map (MonoidHom.mulSingle C i) := by rw [Sims.project,gen]
  apply le_antisymm
  · apply (closure_le _).mpr
    intro x m
    obtain ⟨i,_,n⟩ := List.mem_flatMap.mp m
    have u := (pi_le_iff.mp (le_refl (Subgroup.pi Set.univ H))) i
    rw [←single] at u
    exact u (subset_closure n)
  apply pi_le_iff.mpr
  intro i
  rw [←single]
  exact closure_mono fun _ m => List.mem_flatMap.mpr
    ⟨i,Finset.mem_toList.mpr (Finset.mem_univ _),m⟩

theorem length (wide : ∀ i, 2 ≤ k i) (small : ∀ i, (T i).length ≤ 4*k i) :
    (word T).length ≤ 4*∏ i, k i := by
  simp only [word,List.length_flatMap,List.length_map,Finset.sum_map_toList]
  refine le_trans (b := ∑ i, 4*k i) (Finset.sum_le_sum fun i _ => small i) ?_
  rw [←Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (LayerModuli.sum_le_product k wide _)

omit [DecidableEq ι] in
theorem perfect (h : ∀ i, Perfect (H i)) : Perfect (Subgroup.pi Set.univ H) := by
  rw [Separation.Perfect,commutator_pi_pi_of_finite]
  exact congrArg (Subgroup.pi Set.univ) (funext fun i => (show ⁅H i,H i⁆ = H i from h i))

end QIso.CutRouter


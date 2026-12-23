import Quasigroup.CutBundle
import Quasigroup.SpecialCriterion

/-! A perfect central extension of a quasisimple group is quasisimple. Apply this at the full image of a live class. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

variable (q : ∀ i, Component (X i)) (onto : ∀ i, Function.Surjective (π i))
    (pf : Perfect (⊤ : Subgroup G))
    (sep : ∀ x y, (∀ i, π i x = π i y) → x = y)

theorem lift_whole (pf : Perfect (⊤ : Subgroup G)) (norm : H.Normal)
    (full : H.map f = ⊤) (c : f.ker ≤ center G) : H = ⊤ := by
  have m : H ⊔ center G = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,hy,e⟩ := mem_map.mp (full.symm ▸ mem_top (f x))
    have z : y⁻¹*x ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
    have k : y * (y⁻¹*x) ∈ H ⊔ center G :=
      mul_mem (mem_sup_left hy) (mem_sup_right (c z))
    rwa [mul_inv_cancel_left] at k
  apply top_unique
  rw [←show ⁅(⊤ : Subgroup G),(⊤ : Subgroup G)⁆ = ⊤ from pf]
  exact Normal.commutator_le_of_self_sup_commutative_eq_top m (center.isMulCommutative _)

theorem simple_over (p : Perfect (⊤ : Subgroup G)) (s : Function.Surjective f)
    (c : (center W).comap f = center G) (t : Component W) (z : center G ≠ ⊤) : Quasi G := by
  refine ⟨p,Special.simple_center z ?_⟩
  intro N n h
  have u : N.map f ≠ ⊤ :=
    fun full => h (lift_whole p n full ((ker_le_comap f (center W)).trans c.le))
  exact (map_le_iff_le_comap.mp (t.central (n.map _ s) u)).trans c.le

include pf in
theorem bundle_perfect (i : I) : Perfect (⊤ : Subgroup (Bundle π i)) := by
  have t := pf.image (bundled π i)
  rwa [map_top_of_surjective _ (total_bundle π i)] at t

include q onto pf in
theorem bundle_simple {i : I} (a : scalar π i ≠ ⊤) : Quasi (Bundle π i) := by
  refine simple_over (bundle_perfect π pf i) (evaluate_full π onto i i rfl)
    (evaluation_center π onto i i rfl) (q i) ?_
  intro t
  apply a
  rw [←bundled_key π onto,scalar,t,comap_top]

end QIso.Cut


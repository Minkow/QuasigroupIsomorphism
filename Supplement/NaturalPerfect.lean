import Supplement.LinearPair.Derived
import Supplement.IsometryPerfect
import Supplement.MatrixUnits
import Quasigroup.SpecialCentral
import Quasigroup.TrimFix

/-!
# Perfection of the natural matrix images

The linear case uses elementary generation in a basis. For forms we
use the displacement argument, with the original quadratic marking.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Subgroup Separation Module Clifford
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]

theorem special_range (K V : Type v) [Field K] [AddCommGroup V] [Module K V]
    [Finite K] [Finite V] :
    ∃ f : Matrix.SpecialLinearGroup (Fin (finrank K V)) K →* (V ≃ₗ[K] V),
      f.range = LinearEquiv.det.ker := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let n := finrank K V
  let W := (Fin n → K) × (Fin 0 → K)
  have d : finrank K V = finrank K W := by
    unfold W
    rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin,add_zero]
  let e := LinearEquiv.ofFinrankEq V W d
  have eq : (Trim.diag e).range = LinearEquiv.det.ker := by
    apply le_antisymm (Trim.diag_le e)
    intro g t
    apply Trim.fixed e t
    · intro y
      rw [show (0,y) = (0 : W) from Prod.ext rfl (Subsingleton.elim _ _),map_zero,map_zero]
    exact fun _ => Subsingleton.elim _ _
  exact ⟨Trim.diag e,eq⟩

theorem special_perfect_of (high : 2 < finrank K V ∨ 3 < Nat.card K) :
    Perfect (LinearEquiv.det.ker : Subgroup (V ≃ₗ[K] V)) := by
  obtain ⟨f,eq⟩ := special_range K V
  have h : Perfect (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin (finrank K V)) K)) :=
    SL.derived (by rw [Fintype.card_fin]; exact high)
  have r := h.image f
  rwa [←MonoidHom.range_eq_map,eq] at r

theorem special_perfect (high : 2 < finrank K V) :
    Perfect (LinearEquiv.det.ker : Subgroup (V ≃ₗ[K] V)) :=
  special_perfect_of (Or.inl high)

theorem special_derived_of (high : 2 < finrank K V ∨ 3 < Nat.card K) :
    ⁅(⊤ : Subgroup (V ≃ₗ[K] V)),⊤⁆ = (LinearEquiv.det.ker : Subgroup (V ≃ₗ[K] V)) := by
  apply le_antisymm
  · apply commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  exact (special_perfect_of high).symm.le.trans (commutator_mono le_top le_top)

theorem special_derived (high : 2 < finrank K V) :
    ⁅(⊤ : Subgroup (V ≃ₗ[K] V)),⊤⁆ = (LinearEquiv.det.ker : Subgroup (V ≃ₗ[K] V)) :=
  special_derived_of (Or.inl high)

theorem Natural.perfect {T : Subgroup (V ≃ₗ[K] V)} (h : Natural T)
    (high : 11 ≤ finrank K V) : Perfect (⊤ : Subgroup T) := by
  rcases h with lin|⟨O,t⟩
  · rw [lin]
    exact perfect_subgroup (special_perfect (by omega))
  have same : Embedded.isometries O = fullGroup O := by ext; rfl
  rw [t,same]
  exact Isometry.perfect O high

end QIso.Supplement

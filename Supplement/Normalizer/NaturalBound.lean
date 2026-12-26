import Supplement.Normalizer.FormLabel
import Supplement.MatrixUnits

/-!
# The linear normalizer bound for natural representations
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Implementer
open Module Polar Subgroup Clifford
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V] [Nontrivial V] {T : Subgroup (V ≃ₗ[K] V)}

omit [Finite K] in
theorem form_bound (O : Model K V) (sub : T ≤ fullGroup O) (irr : Spans T) (mv : Moves T) :
    Nat.card (Carriers T) ≤ Nat.card V * Nat.card (fullGroup O) := by
  letI := finiteLinear K V
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let e : Dual K V ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq
  obtain ⟨z,n⟩ := exists_ne (0 : V)
  let label (f : Carriers T) := e (row O f.val z)
  apply Index.label_count (fullGroup O) (fun f : Carriers T => f.val⁻¹)
    (fun _ _ h => Subtype.ext (inv_injective h)) label
  intro f h eq
  rw [inv_inv]
  exact same_row O sub irr mv f h n (e.injective eq)

omit [Finite K] in
theorem special_bound (det : T = LinearEquiv.det.ker) :
    Nat.card (Carriers T) ≤ Nat.card V * Nat.card T := by
  letI := finiteLinear K V
  obtain ⟨z,n⟩ := exists_ne (0 : V)
  let label (f : Carriers T) := (LinearEquiv.det f.val).val • z
  apply Index.label_count T Subtype.val Subtype.val_injective label
  intro f h e
  have eq : LinearEquiv.det f.val = LinearEquiv.det h.val :=
    Units.ext (smul_left_injective K n e)
  apply det.ge
  rw [MonoidHom.mem_ker,map_mul,map_inv,eq,inv_mul_cancel]

theorem natural_bound (n : Natural T) (hi : 35 < finrank K V) (irr : Spans T) (mv : Moves T) :
    Nat.card (Carriers T) ≤ Nat.card V ^ 2 * Nat.card T := by
  rcases n with e|⟨O,e⟩
  · refine (special_bound e).trans (Nat.mul_le_mul_right _ ?_)
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.card_pos (α := V)) (by decide : 1 ≤ 2)
  have id : T = (⁅fullGroup O,fullGroup O⁆ : Subgroup _) := e
  have sub : T ≤ fullGroup O := id.le.trans (commutator_le_self _)
  have b := Isometry.derived_bound O hi
  rw [←id] at b
  refine (form_bound O sub irr mv).trans ?_
  rw [sq,mul_assoc]
  exact Nat.mul_le_mul_left _ b

end QIso.Supplement.Implementer

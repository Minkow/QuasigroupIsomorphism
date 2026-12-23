import Quasigroup.Dual
import Quasigroup.Merge
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Corrections, target shifts and the full lifted coset (§7)

All corrections multiply on the left. Row errors take values in the
quotients by the legal local subspaces. Uniqueness in these quotients
and composition of legal lifts imply the cocycle identity.
-/
set_option autoImplicit false
noncomputable section
namespace QIso.Gluing
open Module
universe u v w x y
variable {G : Type u} [Group G] {B : Type v} [Group B]

/-- Lifts of the projected generators and the entire kernel suffice.
This also applies after projection away from auxiliary domains. -/
theorem generate_lifts (π : G →* B) (H : Subgroup G) (L K : Set G)
    (legal : L ⊆ H) (covers : Subgroup.closure (π '' L) = H.map π)
    (kernel : Subgroup.closure K = H ⊓ π.ker) :
    Subgroup.closure (L ∪ K) = H := by
  have hL := (Subgroup.closure_le H).mpr legal
  have hK : Subgroup.closure K ≤ H := kernel.trans_le inf_le_left
  apply le_antisymm
  · exact (Subgroup.closure_le _).mpr
      (Set.union_subset legal ((Subgroup.closure_le _).mp hK))
  · intro g hg
    have him := Subgroup.mem_map_of_mem π hg
    rw [← covers, ← MonoidHom.map_closure] at him
    obtain ⟨l, hl, he⟩ := Subgroup.mem_map.mp him
    have rem : l⁻¹ * g ∈ Subgroup.closure K := by
      rw [kernel, Subgroup.mem_inf, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
      exact ⟨H.mul_mem (H.inv_mem (hL hl)) hg, rfl⟩
    have l' : l ∈ Subgroup.closure (L ∪ K) :=
      Subgroup.closure_mono Set.subset_union_left hl
    have k' : l⁻¹ * g ∈ Subgroup.closure (L ∪ K) :=
      Subgroup.closure_mono Set.subset_union_right rem
    simpa only [mul_inv_cancel_left] using (Subgroup.closure (L ∪ K)).mul_mem l' k'

variable {D : Type w} [AddCommGroup D] [DistribMulAction G D]

structure Patch (G : Type u) (D : Type w) [Group G] [AddCommGroup D]
    [DistribMulAction G D] where
  legal : G → D → Prop
  unique : ∀ g, ∃! y, legal g y
  combine : ∀ g h a b, legal g a → legal h b → legal (g*h) (a + g • b)

namespace Patch
variable (P : Patch G D)
def error (g : G) : D := (P.unique g).choose

theorem fixes (g : G) : P.legal g (P.error g) := (P.unique g).choose_spec.1

theorem legal_iff (g : G) (d : D) : P.legal g d ↔ P.error g = d :=
  ⟨fun h => ((P.unique g).choose_spec.2 d h).symm, fun h => h ▸ P.fixes g⟩

theorem cocycle (g h : G) : P.error (g*h) = P.error g + g • P.error h :=
  (P.legal_iff _ _).mp (P.combine g h _ _ (P.fixes _) (P.fixes _))

@[simp] theorem identity : P.error 1 = 0 := by
  have h := P.cocycle 1 1
  rw [one_mul, one_smul] at h
  exact (add_left_cancel (show P.error 1 + P.error 1 = P.error 1 + 0 from
    h.symm.trans (add_zero _).symm))

theorem inverse (g : G) : P.error g⁻¹ = -(g⁻¹ • P.error g) := by
  have h := P.cocycle g⁻¹ g
  rw [inv_mul_cancel, P.identity] at h
  exact eq_neg_of_add_eq_zero_left h.symm

def homogeneous : Subgroup G where
  carrier := {g | P.error g = 0}
  one_mem' := P.identity
  mul_mem' := by
    intro g h hg hh
    change P.error g = 0 at hg
    change P.error h = 0 at hh
    change P.error (g*h) = 0
    rw [P.cocycle, hg, hh, smul_zero, add_zero]
  inv_mem' := by
    intro g hg
    change P.error g = 0 at hg
    change P.error g⁻¹ = 0
    rw [P.inverse, hg, smul_zero, neg_zero]

/-- The solution set above an exact target is a left coset. -/
theorem full_coset {u : G} {t : D} (rep : P.error u = t) (g : G) :
    P.error g = t ↔ g ∈ coset u P.homogeneous := by
  change P.error g = t ↔ P.error (u⁻¹*g) = 0
  rw [P.cocycle, P.inverse, rep, neg_add_eq_zero]
  exact ⟨fun h => by rw [h], fun h => by
    simpa only [smul_inv_smul] using congrArg (fun x => u • x) h.symm⟩

def reset (u : G) (t : D) := u⁻¹ • (t - P.error u)

/-- Both normalizations use the same identity. At t=0 the new target
is -u⁻¹ b(u). -/
theorem reset_identity (u g : G) (t : D) :
    P.error (u*g) - t = u • (P.error g - P.reset u t) := by
  rw [P.cocycle, reset, smul_sub, smul_inv_smul]
  abel

theorem two_resets (u h g : G) (t : D) :
    P.error (u*h*g) = t ↔ P.error g = P.reset h (P.reset u t) := by
  rw [mul_assoc, ← sub_eq_zero, P.reset_identity, smul_eq_zero_iff_eq,
    P.reset_identity, smul_eq_zero_iff_eq, sub_eq_zero]

end Patch

variable {k : Type x} [Field k] {E : Type y} [AddCommGroup E]
  [Module k E] [Module k D]

structure Layer (P : Patch G D) (π : G →* B) (T : E →ₗ[k] D) where
  shift : E → G
  active : ∀ (x : E) (y : D), shift x • y = y
  base : ∀ x, π (shift x) = 1
  fiber : ∀ g h, π g = π h → ∃ x, g = shift x * h
  minus : ∀ x, P.legal (shift x) (-(T x))
  stable : ∀ (g : G) (y : D), y ∈ LinearMap.range T → g • y ∈ LinearMap.range T

namespace Layer
variable {P : Patch G D} {π : G →* B} {T : E →ₗ[k] D} (C : Layer P π T)

include C
theorem corrected (x : E) (g : G) :
    P.error (C.shift x * g) = P.error g - T x := by
  rw [P.cocycle, (P.legal_iff _ _).mp (C.minus x), C.active, sub_eq_add_neg, add_comm]

theorem lift_independent {g h : G} (same : π g = π h) :
    (LinearMap.range T).mkQ (P.error g) = (LinearMap.range T).mkQ (P.error h) := by
  obtain ⟨x, rfl⟩ := C.fiber _ _ same
  rw [C.corrected]
  apply (Submodule.Quotient.eq _).mpr
  exact ⟨-x, by rw [map_neg]; abel⟩

theorem solves (g : G) (t : D) :
    (∃ h, π h = π g ∧ P.error h = t) ↔
    (LinearMap.range T).mkQ (P.error g) = (LinearMap.range T).mkQ t := by
  constructor
  · rintro ⟨h, he, rfl⟩
    exact C.lift_independent he.symm
  · intro h
    obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).mp h
    refine ⟨C.shift x * g, by rw [map_mul, C.base, one_mul], ?_⟩
    rw [C.corrected, hx]
    abel

theorem target (u g : G) (t : D) :
    (∃ h, π h = π (u*g) ∧ P.error h = t) ↔
    (LinearMap.range T).mkQ (P.error g) = (LinearMap.range T).mkQ (P.reset u t) := by
  rw [C.solves]
  change Submodule.Quotient.mk _ = (Submodule.Quotient.mk _ : D ⧸ LinearMap.range T) ↔
    Submodule.Quotient.mk _ = (Submodule.Quotient.mk _ : D ⧸ LinearMap.range T)
  rw [Submodule.Quotient.eq, Submodule.Quotient.eq, P.reset_identity]
  exact ⟨fun h => by simpa only [inv_smul_smul] using C.stable u⁻¹ _ h, C.stable u _⟩

theorem correctors {g : G} {t : D} {x : E} (hx : P.error (C.shift x*g) = t) (y : E) :
    P.error (C.shift y*g) = t ↔ y-x ∈ LinearMap.ker T := by
  rw [← hx, C.corrected, C.corrected, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact sub_right_inj

end Layer
end QIso.Gluing

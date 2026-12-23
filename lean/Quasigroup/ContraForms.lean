import Quasigroup.ProtectedForms

/-! Contravariant transport of forms. The prescribed source
and target are tested in the same order as the cocycle equation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Glue Gluing Module Pairing
universe u v w t i j r
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {ι : Type i} {σ : Type j} {δ : Type t} {G : Type w} [Group G]
    {M : Type r} [AddCommGroup M] [DistribMulAction G M]

namespace Frame
variable (ρ : G →* (End k V)ˣ)

def act (ι : Type i) : DistribMulAction G (Forms k V ι) where
  smul g A i := (A i).comp (ρ g⁻¹).val (ρ g⁻¹).val
  one_smul A := by
    ext i x y
    change A i ((ρ (1 : G)⁻¹).val x) ((ρ (1 : G)⁻¹).val y) = A i x y
    rw [inv_one,map_one]
    rfl
  mul_smul g h A := by
    ext i x y
    change A i ((ρ (g*h)⁻¹).val x) ((ρ (g*h)⁻¹).val y) =
      A i ((ρ h⁻¹).val ((ρ g⁻¹).val x)) ((ρ h⁻¹).val ((ρ g⁻¹).val y))
    rw [mul_inv_rev,map_mul]
    rfl
  smul_add _ _ _ := by ext; rfl
  smul_zero _ := by ext; rfl

theorem transport (A B : Forms k V ι) (g : G) :
    letI := act ρ ι
    g • A = B ↔ ∀ i x y, A i x y = B i ((ρ g).val x) ((ρ g).val y) := by
  letI := act ρ ι
  constructor
  · rintro rfl i x y
    change A i x y = A i ((ρ g⁻¹).val ((ρ g).val x)) ((ρ g⁻¹).val ((ρ g).val y))
    rw [map_inv,← End.mul_apply,← End.mul_apply,Units.inv_mul,End.one_apply,End.one_apply]
  intro e
  ext i x y
  change A i ((ρ g⁻¹).val x) ((ρ g⁻¹).val y) = B i x y
  rw [e,map_inv,back,back]

variable [Finite k] [FiniteDimensional k V] (D : Frame k V σ δ)

def move (faith : Function.Injective ρ) (preserve : ∀ g, ρ g ∈ D.group)
    (b : ℕ) (low : ρ.range.relIndex D.group ≤ b) (A B : Forms k V ι) :
    letI := act ρ ι
    {r : Reply G // r.Correct (fun g => g • A = B)} := by
  letI := act ρ ι
  let t := D.restrict ρ faith b low A B
  refine ⟨t.val,fun g => ?_⟩
  refine (transport ρ A B g).trans (Iff.trans ?_ (t.property g))
  exact ⟨fun m => ⟨preserve g,m⟩,fun h => h.2⟩

end Frame
end QIso.Congruence

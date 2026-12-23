import Quasigroup.EliminationCollect
import Quasigroup.OrdinaryModel

/-! The single target for tests is the entire bilinear-form space. Its
dimension is quadratic and the uncompressed list of tests is quartic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Congruence
open Gluing Gluing.Patch Pairing Module Elimination Short
universe u v w i t r
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
  {M : Type w} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
  (ρ : G →* (End (ZMod p) V)ˣ) (S : List G)

abbrev Bil (p : ℕ) [Fact p.Prime] (V : Type v) [AddCommGroup V] [Module (ZMod p) V] :=
  V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p

def bilAct : DistribMulAction G (Bil p V) where
  smul g B := LinearMap.BilinForm.comp B (ρ g⁻¹).val (ρ g⁻¹).val
  smul_zero _ := by ext; rfl
  smul_add _ _ _ := by ext; rfl
  one_smul B := by
    letI := Frame.act ρ Unit
    exact congrFun (one_smul G (fun _ : Unit => B)) ()
  mul_smul g h B := by
    letI := Frame.act ρ Unit
    exact congrFun (mul_smul g h (fun _ : Unit => B)) ()

def count (p : ℕ) [Fact p.Prime] (M V : Type*) [AddCommGroup M] [Module (ZMod p) M]
    [AddCommGroup V] [Module (ZMod p) V] := finrank (ZMod p) (M →ₗ[ZMod p] Bil p V)

variable [FiniteDimensional (ZMod p) V] [FiniteDimensional (ZMod p) M]
  {a h : ℕ}

theorem bil_size : finrank (ZMod p) (Bil p V) = finrank (ZMod p) V ^ 2 := by
  change finrank (ZMod p) (V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) = _
  rw [finrank_linearMap,finrank_linearMap,finrank_self,mul_one,pow_two]

theorem count_eq : count p M V = finrank (ZMod p) M * finrank (ZMod p) V ^ 2 := by
  letI : Module.Free (ZMod p) (Bil p V) := Module.Free.of_divisionRing (ZMod p) (Bil p V)
  rw [count,finrank_linearMap (ZMod p) (ZMod p) M (Bil p V),bil_size]

theorem count_le (input : finrank (ZMod p) M ≤ h^2) (width : finrank (ZMod p) V ≤ h) :
    count p M V ≤ h^4 := by
  rw [count_eq,show (4 : ℕ) = 2+2 by rfl,pow_add]
  exact Nat.mul_le_mul input (Nat.pow_le_pow_left width _)

theorem tuple_size : finrank (ZMod p) (Forms (ZMod p) V (Fin a)) =
    a * finrank (ZMod p) V ^ 2 := by
  change finrank _ (Fin a → Bil p V) = _
  rw [finrank_pi_fintype]
  simp [bil_size]

end QIso.Congruence

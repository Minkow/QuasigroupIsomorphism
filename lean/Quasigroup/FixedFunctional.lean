import Quasigroup.FlagStep
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A finite p-group admits a nonzero invariant functional on any
nonzero invariant space over the prime field. We extend it to the
ambient space without asserting invariance of the extension there. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Moving
open Gluing Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

variable {D : Submodule (ZMod p) V} (stable : InvariantUnder G D.toAddSubgroup)

def precompose (g : G) : D →ₗ[ZMod p] D :=
  (DistribMulAction.toAddMonoidHom V g).toZModLinearMap p |>.restrict
    (fun v hv => stable g v hv)

def onDual : MulAction G (D →ₗ[ZMod p] ZMod p) where
  smul g f := f.comp (precompose stable g⁻¹)
  one_smul f := by
    ext v
    change f (precompose stable (1 : G)⁻¹ v) = f v
    exact congrArg f (Subtype.ext (by
      change (1 : G)⁻¹ • v.val = v.val
      rw [inv_one,one_smul]))
  mul_smul a b f := by
    ext v
    change f (precompose stable (a*b)⁻¹ v) = f (precompose stable b⁻¹ (precompose stable a⁻¹ v))
    exact congrArg f (Subtype.ext (by
      change (a*b)⁻¹ • v.val = b⁻¹ • a⁻¹ • v.val
      rw [mul_inv_rev,mul_smul]))

include stable
theorem functional [Finite V] (hp : IsPGroup p G) (nonzero : D ≠ ⊥) :
    ∃ f : V →ₗ[ZMod p] ZMod p,
      (∀ g : G, ∀ v ∈ D, f (g • v) = f v) ∧ ¬ D ≤ LinearMap.ker f := by
  letI : Nontrivial D := Submodule.nontrivial_iff_ne_bot.mpr nonzero
  letI : FiniteDimensional (ZMod p) D := Module.Finite.of_finite
  let T := D →ₗ[ZMod p] ZMod p
  letI : MulAction G T := onDual stable
  letI : Finite T := Module.finite_of_finite (ZMod p)
  have h : p ∣ Nat.card T := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card]
    exact dvd_pow_self _ (Module.finrank_pos.ne')
  obtain ⟨f,fix,ne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point T h
    (show (0 : T) ∈ MulAction.fixedPoints G T from fun _ => rfl)
  obtain ⟨r,e⟩ := LinearMap.exists_extend f
  have t (x : D) : r x.val = f x := DFunLike.congr_fun e x
  refine ⟨r,?_,?_⟩
  · intro g x hx
    have a := DFunLike.congr_fun (fix g⁻¹) (⟨x,hx⟩ : D)
    change f (precompose stable (g⁻¹)⁻¹ ⟨x,hx⟩) = f ⟨x,hx⟩ at a
    rw [inv_inv,← t,← t] at a
    exact a
  intro le
  apply ne
  ext v
  exact ((t v).symm.trans (LinearMap.mem_ker.mp (le v.property))).symm

end QIso.Moving

import Quasigroup.FixedFunctional

/-! Averaging in a vector space over the prime field. The
constant law records the necessary nondivisibility hypothesis. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Coefficient
universe u v w t
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    {W : Type w} [AddCommGroup W] [Module (ZMod p) W]
    {I : Type u} [Fintype I]

def mean (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (f : I → V) :=
  (Fintype.card I : ZMod p)⁻¹ • ∑ i, f i

theorem add_mean (f g : I → V) :
    mean p (fun i => f i+g i) = mean p f + mean p g := by
  rw [mean,mean,mean,Finset.sum_add_distrib,smul_add]

theorem sub_mean (f g : I → V) :
    mean p (fun i => f i-g i) = mean p f - mean p g := by
  rw [mean,mean,mean,Finset.sum_sub_distrib,smul_sub]

theorem reindex_mean (f : I → V) (e : I ≃ I) : mean p (fun i => f (e i)) = mean p f := by
  rw [mean,mean,Equiv.sum_comp e]

theorem map_mean (α : V →+ W) (f : I → V) :
    α (mean p f) = mean p (fun i => α (f i)) := by
  rw [mean,mean,ZMod.map_smul,map_sum]

theorem mean_mem (D : AddSubgroup V) {f : I → V} (h : ∀ i, f i ∈ D) : mean p f ∈ D := by
  change mean p f ∈ D.toZModSubmodule p
  exact (D.toZModSubmodule p).smul_mem _ (D.sum_mem fun i _ => h i)

theorem const_mean (h : ¬ p ∣ Nat.card I) (v : V) : mean p (fun _ : I => v) = v := by
  rw [Nat.card_eq_fintype_card] at h
  have e := mt (ZMod.natCast_eq_zero_iff _ _).mp h
  rw [mean,Finset.sum_const,Finset.card_univ,←Nat.cast_smul_eq_nsmul (ZMod p),inv_smul_smul₀ e]

structure Retract {A : Type*} [AddCommGroup A] (U : AddSubgroup A) where
  f : A →+ A
  into : ∀ x, f x ∈ U
  same : ∀ x ∈ U, f x = x

def projection (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (U : AddSubgroup V) :
    Retract U := by
  let D := U.toZModSubmodule p
  let extn := LinearMap.exists_extend (LinearMap.id : D →ₗ[ZMod p] D)
  let g := extn.choose
  have e := extn.choose_spec
  exact ⟨D.subtype.toAddMonoidHom.comp g.toAddMonoidHom,fun x => (g x).property,
    fun x hx => congrArg Subtype.val (DFunLike.congr_fun e (⟨x,hx⟩ : D))⟩

end QIso.Coefficient

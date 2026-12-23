import Quasigroup.CrossSize

/-! A gap in the degrees of genuine quotient representations
suffices. Two spaces of endomorphisms cost at most a fourth power. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type u} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {W : Type u} [Group W] {π : G →* W}

def Gap (W : Type u) [Group W] (p b : ℕ) : Prop :=
  ∀ {M : Type u} [AddCommGroup M] [Finite M] {l : ℕ}, Nat.Coprime p l →
    Small M l b → ∀ ρ : Rep W M, ρ.ker = ⊤

theorem descended (π : G →* W) (sur : Function.Surjective π)
    (σ : Rep G M) (le : π.ker ≤ σ.ker) : ∃ ρ : Rep W M, ∀ g, ρ (π g) = σ g :=
  ⟨π.liftOfSurjective sur ⟨σ,le⟩,fun _ =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩

theorem from_below (π : G →* W) (ρ : Rep W M) (σ : Rep G M)
    (e : ∀ g, ρ (π g) = σ g) (z : ρ.ker = ⊤) : σ.ker = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  rw [MonoidHom.mem_ker,←e]
  exact (show π x ∈ ρ.ker by rw [z]; trivial)

theorem finite_end (M : Type u) [AddCommGroup M] [Finite M] : Finite (End M) :=
  Finite.of_injective (fun f : End M => ⇑f) DFunLike.coe_injective

variable [Finite M] (sur : Function.Surjective π) (cop : Nat.Coprime p l)

include sur cop

theorem Gap.fixed (gap : Gap W p b) (size : Small M l b) (ρ : Rep G M) :
    (onFix ρ π.ker).ker = ⊤ := by
  obtain ⟨σ,e⟩ := descended π sur _ (fixed_kernel ρ π.ker)
  exact from_below π σ _ e (gap cop (size.part _) σ)

theorem Gap.kernel [Group.IsNilpotent π.ker] (gap : Gap W p (a^4))
    (pf : Perfect (⊤ : Subgroup G)) (size : Small M l a) (ρ : Rep G M) : ρ.ker = ⊤ := by
  haveI := finite_end M
  haveI := finite_end (hull ρ π.ker)
  have t := size.end_size
  have q := (t.part (hull ρ π.ker)).end_size
  apply two_tests ρ π.ker pf
  · refine gap.fixed sur cop (t.weaken ?_) _
    rw [show a^4 = a*a*(a*a) by rw [←pow_two,←pow_two,←pow_mul]]
    exact Nat.le_mul_self _
  apply gap.fixed sur cop _ _
  simpa only [show a^4 = a*a*(a*a) by rw [←pow_two,←pow_two,←pow_mul]] using q

end QIso.Cross

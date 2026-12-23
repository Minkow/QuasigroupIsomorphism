import Quasigroup.CrossDoubling
import Quasigroup.CrossPower

/-! Two passes of the difference bound and two centralizer tests
reduce arbitrary nilpotent kernels to genuine quotient actions. -/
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

variable {I : Type w} {s : I → G} {ρ : Rep G M} {t : I → W} {n : ℕ}

theorem end_tor (h : ∀ v : M, l • v = 0) (f : End M) : l • f = 0 := by
  apply AddMonoidHom.ext
  intro v
  rw [AddMonoidHom.nsmul_apply]
  exact h _

theorem part_tor (h : ∀ v : M, l • v = 0) (U : AddSubgroup M) :
    ∀ v : U, l • v = 0 := fun v => Subtype.ext (h v.val)

def Detect (t : I → W) (l n : ℕ) : Prop :=
  ∀ {M : Type u} [AddCommGroup M], (∀ v : M, l • v = 0) →
    ∀ ρ : Rep W M, Kills ρ t n → ρ.ker = ⊤

theorem Kills.below (h : Kills ρ s n) {σ : Rep W M}
    (e : ∀ i, σ (t i) = ρ (s i)) : Kills σ t n := by
  intro L nd len
  have q : (fun i => act σ (t i)-1) = (fun i => act ρ (s i)-1) := by
    funext i
    exact congrArg (fun u : (End M)ˣ => u.val-1) (e i)
  rw [word,q]
  exact h L nd len

variable (sur : Function.Surjective π) (e : ∀ i, π (s i) = t i)
include sur e

theorem Detect.fixed (test : Detect t l n) (tor : ∀ v : M, l • v = 0)
    (h : Kills ρ s n) : (onFix ρ π.ker).ker = ⊤ := by
  obtain ⟨σ,eq⟩ := descended π sur _ (fixed_kernel ρ π.ker)
  apply from_below π σ _ eq
  apply test (part_tor tor _) σ
  apply (h.restrict (fixed_stable ρ π.ker)).below
  intro i
  rw [←e]
  exact eq _

theorem Detect.lifted [Group.IsNilpotent π.ker] (test : Detect t l 9)
    (c : ∀ i j, Commute (s i) (s j)) (pf : Perfect (⊤ : Subgroup G))
    (tor : ∀ v : M, l • v = 0) (h : Triple ρ s) : ρ.ker = ⊤ := by
  have h5 : Kills (adj ρ) s 5 := h.kills.doubled c
  have t5 := end_tor tor
  have h9 : Kills (adj (onHull ρ π.ker)) s 9 :=
    (h5.restrict (hull_stable ρ π.ker)).doubled c
  have t9 := end_tor (part_tor t5 (hull ρ π.ker))
  exact two_tests ρ π.ker pf
    (test.fixed sur e t5 (h5.weaken (by decide))) (test.fixed sur e t9 h9)

end QIso.Cross

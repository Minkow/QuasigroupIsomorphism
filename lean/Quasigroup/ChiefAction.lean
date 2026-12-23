import Quasigroup.ClosedExtension
import Quasigroup.AtomPrime

/-! The only cross-characteristic input for the radical is a bound
on elementary abelian actions of perfect groups with p-kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

namespace Extension
variable {W : Type u} [Group W] {D : Type u} [Group D]
    {π : G →* W} {η : W →* D} {x y : G}

variable {p l a : ℕ}

def NoSmall (W : Type u) [Group W] (p a : ℕ) : Prop :=
  ∀ {P : Type u} [Group P] [Finite P] (f : P →* W), Function.Surjective f →
    Perfect (⊤ : Subgroup P) → IsPGroup p f.ker → Nat.card f.ker ≤ 2^a →
    ∀ {M : Type u} [Group M] [Finite M] {l : ℕ}, l.Prime → l ≠ p →
    (∀ x y : M, Commute x y) → (∀ x : M, x^l = 1) → Nat.card M ≤ 2^a →
    ∀ (ρ : P →* MulAut M) (x : P), ρ x = 1

theorem action_kernel [H.Normal] (comm : ∀ x ∈ H, ∀ y ∈ H, Commute x y) :
    H ≤ (MulAut.conjNormal (H := H)).ker := by
  intro x m
  apply MonoidHom.mem_ker.mpr
  apply MulEquiv.ext
  intro y
  apply Subtype.ext
  change x*y.val*x⁻¹ = y.val
  rw [(comm _ m _ y.property).eq,mul_inv_cancel_right]

theorem from_action [H.Normal] (k : ∀ x : G, MulAut.conjNormal (H := H) x = 1) :
    Central H := by
  rw [central_iff]
  intro x m
  apply mem_center_iff.mpr
  intro y
  have e := DFunLike.congr_fun (k y) (⟨x,m⟩ : H)
  exact mul_inv_eq_iff_eq_mul.mp (show y*x*y⁻¹ = x from congrArg Subtype.val e)

theorem NoSmall.on_chief [Finite G] [H.Normal] (test : NoSmall W p a)
    (pf : Perfect (⊤ : Subgroup G)) (f : G ⧸ H →* W) (onto : Function.Surjective f)
    (pg : IsPGroup p f.ker) (room : Nat.card f.ker ≤ 2^a)
    (prime : l.Prime) (ne : l ≠ p) (elementary : Socle.Elementary l H)
    (size : Nat.card H ≤ 2^a) : Central H := by
  obtain ⟨comm,ord⟩ := elementary prime.ne_zero
  let ρ := QuotientGroup.lift H MulAut.conjNormal (action_kernel comm)
  apply from_action
  intro x
  exact test f onto (perfect_quotient pf H) pg room prime ne
    (fun a b : H => Subtype.ext (comm _ a.property _ b.property).eq)
    (fun a : H => Subtype.ext (ord _ a.property)) size ρ (QuotientGroup.mk' H x)

end Extension
end QIso.Separation

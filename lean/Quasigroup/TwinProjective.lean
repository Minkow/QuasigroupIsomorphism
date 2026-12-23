import Quasigroup.TwinCore

/-! Projective agreement means agreement up to an element of the additive centralizer. No homomorphism on the covering groups is part of this condition. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {m n L k : ℕ}

variable {X : Type t} [AddCommGroup X] {Y : Type j} [AddCommGroup Y]

def commuteOn (σ : B →* AddAut Y) (z : AddAut Y) := ∀ b, Commute z (σ b)

def commutative (σ : B →* AddAut Y) :=
  ∀ z w, commuteOn σ z → commuteOn σ w → Commute z w

def across (e : X ≃+ Y) (ρ : A →* AddAut X) : A →* AddAut Y where
  toFun a := (e.symm.trans (ρ a)).trans e
  map_one' := by
    apply AddEquiv.ext
    intro x
    rw [map_one]
    exact e.apply_symm_apply x
  map_mul' a b := by
    apply AddEquiv.ext
    intro x
    rw [map_mul]
    change e (ρ a (ρ b (e.symm x))) = e (ρ a (e.symm (e (ρ b (e.symm x)))))
    rw [e.symm_apply_apply]

def Projective (ρ : A →* AddAut X) (σ : B →* AddAut Y)
    (α : (A ⧸ center A) ≃* (B ⧸ center B)) :=
  ∃ e : X ≃+ Y, ∀ a b, α (QuotientGroup.mk a) = QuotientGroup.mk b →
    commuteOn σ ((σ b)⁻¹ * across e ρ a)

namespace Discrepancy
variable {W : Type i} [Group W] (x y : G →* W)
  (c : ∀ g h : G, Commute ((y g)⁻¹ * x g) (y h))

def ratio (c : ∀ g h : G, Commute ((y g)⁻¹ * x g) (y h)) : G →* W where
  toFun g := (y g)⁻¹ * x g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul,map_mul,mul_inv_rev,mul_assoc (y h)⁻¹,←mul_assoc (y g)⁻¹,
      ←mul_assoc,← (c g h).inv_right.eq,mul_assoc]

theorem vanish (a : ∀ g h : G, Commute ((y g)⁻¹ * x g) ((y h)⁻¹ * x h)) :
    (⁅(⊤ : Subgroup G),⊤⁆ : Subgroup G) ≤ (ratio x y c).ker := by
  apply commutator_le.mpr
  intro g _ h _
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact (a g h).eq

end Discrepancy

end QIso.Twins

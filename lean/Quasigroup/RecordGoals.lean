import Quasigroup.StateUnion
import Mathlib.GroupTheory.GroupAction.Basic

/-! Set and point transport under a prescribed generator coset.
Fixed pairs can be retained in both sets through all subsequent calls. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]
variable {X : Type v} [MulAction G X]

def Maps (A B : Finset X) (g : G) := ∀ x, x ∈ A ↔ g • x ∈ B

def keeps (G : Type u) [Group G] [MulAction G X] (A : Finset X) : Subgroup G where
  carrier := {g | Maps A A g}
  one_mem' := fun x => by rw [one_smul]
  mul_mem' := fun {a b} ha hb x => by rw [mul_smul]; exact (hb x).trans (ha (b • x))
  inv_mem' := fun {a} ha x => by simpa only [smul_inv_smul] using (ha (a⁻¹ • x)).symm

variable (r : G) (S : List G) (A B : Finset X)

theorem change_rep {u : G} (m : u ∈ coset r (groupOf S)) (g : G) :
    g ∈ coset r (groupOf S) ↔ u⁻¹*g ∈ groupOf S := by
  have a : r⁻¹*u ∈ groupOf S := m
  constructor
  · intro h
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
      (groupOf S).mul_mem ((groupOf S).inv_mem a) (show r⁻¹*g ∈ groupOf S from h)
  intro h
  change r⁻¹*g ∈ groupOf S
  simpa only [mul_assoc,mul_inv_cancel_left] using (groupOf S).mul_mem a h

def point (x y : X) : Goal G where
  source := stabilizes x ⊓ groupOf S
  accepts g := g ∈ coset r (groupOf S) ∧ g • x = y
  cosets u h g := by
    rw [change_rep r S h.1]
    change (_ ∧ g • x = y) ↔ (u⁻¹*g) • x = x ∧ _
    rw [mul_smul,inv_smul_eq_iff,h.2,and_comm]
    rfl

def goal : Goal G where
  source := keeps G A ⊓ groupOf S
  accepts g := g ∈ coset r (groupOf S) ∧ Maps A B g
  cosets u h g := by
    rw [change_rep r S h.1]
    change (_ ∧ Maps A B g) ↔ Maps A A (u⁻¹*g) ∧ _
    rw [and_comm]
    refine and_congr_left fun _ => forall_congr' fun x => ?_
    rw [mul_smul]
    have t := h.2 (u⁻¹ • g • x)
    rw [smul_inv_smul] at t
    exact iff_congr Iff.rfl t.symm

theorem orbit_order (x : X) :
    Nat.card ((point r S x x).source) * Nat.card (MulAction.orbit (groupOf S) x) =
      Nat.card (groupOf S) := by
  have m := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) (stabilizes x ⊓ groupOf S)
    (groupOf S) bot_le inf_le_right
  rw [Subgroup.relIndex_bot_left,Subgroup.relIndex_bot_left,Subgroup.inf_relIndex_right] at m
  rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (groupOf S) x)]
  exact m

variable [DecidableEq X]

theorem maps_iff {g : G} : Maps A B g ↔ A.image (g • ·) = B := by
  constructor
  · intro h
    ext y
    obtain ⟨x,rfl⟩ := MulAction.surjective g y
    simp only [Finset.mem_image,(MulAction.injective g).eq_iff,exists_eq_right]
    exact h _
  intro eq x
  rw [←eq]
  simp only [Finset.mem_image,(MulAction.injective g).eq_iff,exists_eq_right]

theorem equal_size {g : G} (h : Maps A B g) : A.card = B.card := by
  rw [←(maps_iff A B).mp h,Finset.card_image_of_injective _ (MulAction.injective g)]

theorem onto {g : G} (equal : A.card = B.card) (h : ∀ x ∈ A, g • x ∈ B) :
    Maps A B g := by
  apply (maps_iff A B).mpr
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · exact Finset.image_subset_iff.mpr h
  rw [Finset.card_image_of_injective _ (MulAction.injective g),equal]

end QIso.Records

import Quasigroup.EnergyPopular

/-! Compute rare sums and the two fibers directly from the table. The input threshold K includes equality on the popular side. -/
set_option autoImplicit false
namespace QIso.Returns
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) {W l d p s : ℕ}

def first (x : X) := A.filter fun a => x-a ∈ B
def rareSum := univ.filter fun x => 0 < (first A B x).card ∧ (first A B x).card < K
def hot := univ.filter fun x => K ≤ (first A B x).card
def second (b : X) := A.filter fun a => b+a ∈ hot A B K
def keep := B.filter fun b => K ≤ (second A B K b).card

def sumsAt : ℕ → Finset X
  | 0 => {0}
  | s+1 => rareSum A (sumsAt s) K

omit [Fintype X] in
theorem in_first {x a : X} : a ∈ first A B x ↔ a ∈ A ∧ x-a ∈ B := mem_filter

theorem in_rare {x : X} :
    x ∈ rareSum A B K ↔ 0 < (first A B x).card ∧ (first A B x).card < K := by
  simp [rareSum]

theorem in_hot {x : X} : x ∈ hot A B K ↔ K ≤ (first A B x).card := by
  simp [hot]

theorem in_second {b a : X} : a ∈ second A B K b ↔ a ∈ A ∧ b+a ∈ hot A B K := mem_filter

theorem in_keep {b : X} :
    b ∈ keep A B K ↔ b ∈ B ∧ K ≤ (second A B K b).card := mem_filter

theorem one (h : 1 < K) : sumsAt A K 1 = A := by
  ext x
  rw [sumsAt,sumsAt,in_rare]
  have u : first A {0} x = if x ∈ A then {x} else ∅ := by
    ext a
    by_cases y : x ∈ A <;> simp [y,first,sub_eq_zero,eq_comm] <;> aesop
  rw [u]
  by_cases y : x ∈ A <;> simp [y,h]

theorem supported :
    rareSum A B K ⊆ (A ×ˢ B).image sums := by
  intro x e
  obtain ⟨a,u⟩ := card_pos.mp ((in_rare _ _ _).mp e).1
  obtain ⟨v,w⟩ := (in_first _ _).mp u
  exact mem_image.mpr ⟨(a,x-a),mem_product.mpr ⟨v,w⟩,by simp [sums]⟩

theorem card_bound (s : ℕ) : (sumsAt A K s).card ≤ A.card ^ s := by
  induction s with
  | zero => simp [sumsAt]
  | succ s ih =>
    rw [sumsAt,pow_succ']
    apply ((card_le_card (supported _ _ _)).trans card_image_le).trans
    rw [card_product]
    exact Nat.mul_le_mul_left _ ih

end QIso.Returns


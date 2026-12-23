import Supplement.Colors.Goal

/-!
# Packing a family of bounded-arity color tables

A position consists of the arity and an ordered tuple. Keeping one
coordinate per table in the value distinguishes several tables of the
same arity. An empty tuple has one position.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Colors
open Equiv
universe u v

def Positions (A : Type) (k : ℕ) := Σ i : Fin (k+1), Fin i.val → A

variable {A : Type} {k : ℕ}

instance [Fintype A] : Fintype (Positions A k) :=
  inferInstanceAs (Fintype (Σ i : Fin (k+1), Fin i.val → A))

instance : MulAction (Perm A) (Positions A k) where
  smul g p := ⟨p.1, g ∘ p.2⟩
  one_smul p := by cases p; rfl
  mul_smul g h p := by cases p; rfl

theorem card_positions [Fintype A] :
    Nat.card (Positions A k) = ∑ i ∈ Finset.range (k+1), Nat.card A ^ i := by
  rw [Positions,Nat.card_sigma]
  simp only [Nat.card_fun,Nat.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => Nat.card A ^ i) (k+1)

theorem sum_powers_le {m : ℕ} (big : 2 ≤ m) (l : ℕ) :
    ∑ i ∈ Finset.range l, m ^ i ≤ m ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ,pow_succ]
    exact (Nat.add_le_add_right ih _).trans (by rw [←mul_two]; exact Nat.mul_le_mul_left _ big)

variable {I : Type u} (r : I → ℕ) {C : I → Type v}

abbrev Tables (A : Type) (r : I → ℕ) (C : I → Type v) := ∀ i, (Fin (r i) → A) → C i

def pack (k : ℕ) (f : Tables A r C) (x : Positions A k) (i : I) : Option (C i) :=
  if t : x.1.val = r i then some (f i (x.2 ∘ Fin.cast t.symm)) else none

theorem preserves_pack (b : ∀ i, r i ≤ k) (f h : Tables A r C) (g : Perm A) :
    Preserves (pack r k f) (pack r k h) g ↔ ∀ i x, f i x = h i (g ∘ x) := by
  constructor
  · intro a i x
    let p : Positions A k := ⟨⟨r i, Nat.lt_succ_of_le (b i)⟩,x⟩
    have e := congrFun (a p) i
    change pack r k f p i = pack r k h ⟨p.1,g ∘ p.2⟩ i at e
    simpa [pack,p] using e
  intro a p
  funext i
  change pack r k f p i = pack r k h ⟨p.1,g ∘ p.2⟩ i
  unfold pack
  by_cases e : p.1.val = r i
  · rw [dif_pos e,dif_pos e,a]
    rfl
  rw [dif_neg e,dif_neg e]

end QIso.Supplement.Colors

import Quasigroup.DerivedList

/-! Compute all successive terms from a single list of generators.
The bit bound on the ambient order is also the round limit. -/
set_option autoImplicit false
namespace QIso.NormalList
open Subgroup Schreier Short
universe u
variable {G : Type u} [Group G] {S T U : List G} {member : G → List G → Bool}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

open Separation

def down (member : G → List G → Bool) (S : List G) (b : ℕ) : ℕ → List G
  | 0 => select member S
  | n+1 => derive member S b (down member S b n)

variable [Finite G] {b : ℕ} (room : Nat.card G < 2^(b+1)) (gen : groupOf S = ⊤)
include ok room gen

theorem computes (n : ℕ) :
    groupOf (down member S b n) = derived (⊤ : Subgroup G) n ∧
      2^(down member S b n).length ≤ Nat.card G := by
  induction n with
  | zero => exact ⟨(generates ok S).trans gen,(short ok S).trans (in_G _)⟩
  | succ n ih =>
    haveI : (groupOf (down member S b n)).Normal := by rw [ih.1]; infer_instance
    obtain ⟨h,s⟩ := step ok gen room (down member S b n)
    rw [down,h,ih.1]
    exact ⟨rfl,s⟩

theorem short_each (n : ℕ) : (down member S b n).length ≤ b :=
  Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((computes ok room gen n).2.trans_lt room))

theorem pair_budget (n : ℕ) : (pairs (down member S b n)).length ≤ b^2 := by
  rw [pair_count]
  exact Nat.pow_le_pow_left (short_each ok room gen n) _

omit [Finite G] ok gen in
theorem sweep_budget (U : List G) (s : 2^U.length ≤ Nat.card G) :
    (sweep S U).length ≤ 2*S.length*b := by
  rw [candidates]
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (s.trans_lt room)))

end QIso.NormalList

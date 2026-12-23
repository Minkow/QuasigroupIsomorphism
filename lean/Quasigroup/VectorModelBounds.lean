import Quasigroup.VectorModelBoard

/-! The parallel graph is additive in the residue orders. Its positions and color numbers are bounded even for an unsplit cyclic modulus. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {n : ℕ} [NeZero n] {G : Type u} [Group G] {X : Type u} [MulAction G X]
    [DecidableEq X] [Fintype X] {Z : Type t} [LinearOrder Z] {S : List G} {B : Deck X}
set_option maxHeartbeats 780000

variable {K : Type} {D : K → Type} [∀ k, AddCommGroup (D k)] [∀ k, DecidableEq (D k)]
    (c : Certified n B S) (φ : ∀ k, ZMod n →+ D k) (O : Deck K) (U : ∀ k, Deck (D k))
    (f h : X → Z)

theorem rows_le : Nat.card (PhaseScan.Index n B S) ≤ Nat.card X := by
  rw [←PhaseScan.num_keys,Nat.card_eq_fintype_card]
  exact PhaseScan.total_le

theorem width [Fintype K] [∀ k, Finite (D k)] :
    (run c φ O U f h).board.degree ≤ Nat.card X + Nat.card X^8 * ∑ k, Nat.card (D k) := by
  letI := finite (PhaseScan.positions n B S)
  have b := rows_le (n := n) (B := B) (S := S)
  exact ((device c).degree φ).trans
    (Nat.add_le_add b (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b 8)))

theorem colors_le (y : (run c φ O U f h).board.X) :
    (run c φ O U f h).board.source y < 2*Nat.card X + 2 ∧
    (run c φ O U f h).board.target y < 2*Nat.card X + 2 := by
  have b := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (rows_le (n := n) (B := B) (S := S))) 2
  have a := palette_bound c φ O U f h y
  exact ⟨a.1.trans_le b,a.2.trans_le b⟩

theorem preserves {A : Type w} [AddCommGroup A] [AddAction A X] [Finite A] [Module (ZMod n) A]
    {d : Shifts.Normalizer G A X} (r : d.Represents (groupOf S)) (g : G)
    (e : ∀ x, f x = h (g • x)) : (run c φ O U f h).board.Match g :=
  (run_iff c φ O U f h g).mpr (((reads r c f h g).mpr e).coarse φ)

end QIso.VectorModel


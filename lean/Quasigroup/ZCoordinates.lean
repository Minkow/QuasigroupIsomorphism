import Quasigroup.GeneratedBatches

/-! Conditional on classical coordinatization, the actual scale at
the geometric exit in (Z9) suffices. All terms used in the amortization
refer to the selected table and the generated subtable. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank FSize Probe Entropy Window ZScale
universe u v
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω] [Fintype Ω]
    {P : Table α} {A : Finset Ω} {M k z n : ℕ} {vy : VeblenYoung.{v}}
    {G : OrbitData P Ω (bound z) M}

theorem OrbitData.at_scale (vy : VeblenYoung.{v}) (G : OrbitData P Ω (bound z) M)
    {other : Provisional A (B z) (bound z)}
    (ready : Ready n z) (sub : Fintype.card α ≤ n)
    (mass : (n : ℝ)^density z ≤ A.card)
    (all : G.Allows A (z^12) (tupleLength (density z)) (B z) other) :
    ∃ L : Layout G A (z^12) (tupleLength (density z)) (depth z) vy, L.U.other = other :=
  G.coordinates vy (lower ready.largeZ.pos) (ZScale.positive ready.largeZ.pos)
    ((Real.rpow_le_rpow (by positivity) (by exact_mod_cast sub)
      (ZScale.positive ready.largeZ.pos).le).trans mass) ready.largeZ.size
    (ready.enough_points mass) ready.largeZ.enough all

namespace Layout
variable (U : Layout G A (z^12) k (depth z) vy)

theorem small_batches (hz : large z) (d : U.selected.labels.Names) :
    (U.U.H.generated U.embedding
      (U.picked.filter fun x => U.U.F.label x = d.val)).card ≤ M*2^(z^6) :=
  (U.batch_bound d).trans (Nat.mul_le_mul_left _ hz.row_size)

theorem has_index : 0 < U.picked.card := by
  have live := U.U.live
  have hm := card_pos.mpr (show A.Nonempty from ⟨_,U.U.start.property⟩)
  exact Nat.pos_of_mul_pos_left ((Nat.pos_of_mul_pos_left
    (hm.trans_le live)).trans_le U.selected.covers)

def growth := Real.logb 2 U.extension.card - Real.logb 2 M

theorem generated_gain : Real.logb 2 U.picked.card ≤ U.growth := by
  have hm : (0:ℝ) < M := by exact_mod_cast G.positive
  have hp : (0:ℝ) < U.picked.card := by exact_mod_cast U.has_index
  have b : (M:ℝ) * U.picked.card ≤ U.extension.card := by exact_mod_cast U.K1.2
  have t := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) b
  rw [Real.logb_mul hm.ne' hp.ne'] at t
  unfold growth
  linarith

theorem matrix_charge (ready : Ready n z)
    (largeM : Real.logb 2 n / z ≤ Real.logb 2 A.card) :
    Real.logb 2 n / (2*z) ≤ U.growth ∧ logOrder U.selected.V ≤ 2 * U.growth := by
  obtain ⟨gain,bits⟩ := U.charge ready largeM
  exact ⟨gain.trans U.generated_gain,
    bits.trans (mul_le_mul_of_nonneg_left U.generated_gain (by norm_num))⟩

end Layout
end QIso.Geometry

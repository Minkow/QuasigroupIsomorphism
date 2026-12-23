import Quasigroup.Refresh
import Quasigroup.SmallerExit

/-! Every located table pays for an orbit image from its own size.
An actual rapid extension pays for its whole tuple from its gain. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v
variable {α : Type u} {β : Type v} {P : Table α} {Q : Table β}
namespace Stage
open ZScale
variable [Fintype α] [Fintype β] (H : Stage P) {z : ℕ}

theorem orbit_mass : Fintype.card H.Orbits * H.S.card ≤ Fintype.card α := by
  rw [← card_univ]
  apply le_trans _ (card_le_univ (H.spanned univ))
  apply H.count_names
  intro i _
  obtain ⟨x,rfl⟩ := H.onto i
  exact ⟨x,H.contains_name (mem_univ _),rfl⟩

theorem location {m : ℕ} (hm : 0 < m) (le : m ≤ H.S.card) :
    Real.logb 2 (Fintype.card H.Orbits) ≤ Real.logb 2 (Fintype.card α) - Real.logb 2 m := by
  haveI : Nonempty H.Orbits := ⟨H.root⟩
  have g : (0:ℝ) < Fintype.card H.Orbits := by exact_mod_cast Fintype.card_pos
  have a : (0:ℝ) < m := by exact_mod_cast hm
  have t := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ)< Fintype.card H.Orbits * (m:ℝ))
    (show (Fintype.card H.Orbits:ℝ) * m ≤ Fintype.card α by
      exact_mod_cast (Nat.mul_le_mul_left _ le).trans H.orbit_mass)
  rw [Real.logb_mul g.ne' a.ne'] at t
  linarith

def gain (T : Finset H.Orbits) := Real.logb 2 (H.spanned T).card - Real.logb 2 H.S.card

variable {H} {T : Finset H.Orbits}

theorem rapid_iff :
    H.Rapid z T ↔ H.root ∉ T ∧ 0 < T.card ∧ T.card ≤ 2 ∧
      (z:ℝ)*(T.card+1) < H.gain T := by
  have a : (0:ℝ) < H.S.card := by exact_mod_cast H.positive
  have b := H.positive.trans_le (card_le_card (H.contains T))
  have b' : (0:ℝ) < (H.spanned T).card := by exact_mod_cast b
  have lg := Real.logb_lt_logb_iff (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ)< (2:ℝ)^(z*(T.card+1))*H.S.card) b'
  rw [Real.logb_mul (by positivity) a.ne',Real.logb_pow,
    Real.logb_self_eq_one (by norm_num),mul_one] at lg
  push_cast at lg
  rw [Rapid,gain,lt_sub_iff_add_lt,lg]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => by
    exact_mod_cast Iff.rfl

theorem Rapid.bits (p : H.Rapid z T) (hz : 0 < z) {d : ℝ}
    (hd : Real.logb 2 (Fintype.card H.Orbits) ≤ d) (pos : 0 ≤ d) :
    (T.card:ℝ) * Real.logb 2 (Fintype.card H.Orbits) ≤ H.gain T * d / z := by
  have lt := (rapid_iff.mp p).2.2.2
  have x : (0:ℝ) < z := by exact_mod_cast hz
  have y : (z:ℝ) * T.card ≤ H.gain T := by linarith
  apply (le_div_iff₀ x).mpr
  rw [mul_comm _ (z:ℝ),← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans (mul_le_mul_of_nonneg_right y pos)

end Stage
end QIso.Geometry

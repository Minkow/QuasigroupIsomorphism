import Quasigroup.OrbitSpan
import Quasigroup.PositiveExit

/-! Failed tests give the smaller-mark alternative at the global
parameters even when the current table is a proper subtable. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Probe FSize ZScale
universe u v
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω] [Fintype Ω]
    {P : Table α} {A : Finset Ω} {M n k b s z : ℕ}

namespace Probe.Failure
variable {x : Ω} {t : Ω → Ω → Finset Ω} (F : Failure A k b (bound z) s x t)

theorem bits :
    (F.args.card+1:ℝ)*(8*z) ≤ Real.logb 2 F.smaller.card ∧
    Real.logb 2 F.smaller.card < Real.logb 2 A.card - (F.args.card+1:ℝ)*(8*z) := by
  have c : 0 < bound z := by unfold bound; positivity
  let r := bound z^(F.args.card+1)
  have a : 0 < r := pow_pos c _
  have d : (0:ℝ) < F.smaller.card := by exact_mod_cast a.trans_le F.drop.1
  have e : (0:ℝ) < r := by exact_mod_cast a
  have l := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) e
    (show (r:ℝ) ≤ F.smaller.card by exact_mod_cast F.drop.1)
  have j := Real.logb_lt_logb (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ) < (r:ℝ)*F.smaller.card)
    (show (r:ℝ)*F.smaller.card < A.card by exact_mod_cast F.drop.2)
  have eq : Real.logb 2 r = (F.args.card+1:ℝ)*(8*z) := by
    unfold r
    rw [Nat.cast_pow,Real.logb_pow,logarithm]
    push_cast
    rfl
  rw [eq] at l
  rw [Real.logb_mul e.ne' d.ne',eq] at j
  exact ⟨l,by linarith⟩

end Probe.Failure
namespace OrbitData
variable (G : OrbitData P Ω (bound z) M)

abbrev Rejection (A : Finset Ω) :=
  Failure A (tupleLength (density z)) (B z) (bound z) (z^12) G.root G.third

theorem smaller_exit {m : ℕ} (hm : 0 < m) (le : m ≤ M)
    (hz : large z) (bad : ¬G.accepts A) :
    ∃ F : G.Rejection A, F.args.card ≤ z^12 ∧ G.root ∉ F.smaller ∧
      (F.args.card+1:ℝ)*(8*z) ≤ Real.logb 2 F.smaller.card ∧
      Real.logb 2 F.smaller.card < Real.logb 2 A.card - (F.args.card+1:ℝ)*(8*z) ∧
      Real.logb 2 F.smaller.card ≤ Real.logb 2 (G.span F.smaller).card - Real.logb 2 M ∧
      Real.logb 2 (Fintype.card Ω) ≤ Real.logb 2 (Fintype.card α) - Real.logb 2 m ∧
      ∀ {β : Type u} [Fintype β] {Γ : Type v} [DecidableEq Γ] [Fintype Γ]
        {Q : Table β} {J : OrbitData Q Γ (bound z) M} {T : Finset Γ}
        (f : Correspondence G J A T), ¬J.accepts T ∧
        (F.candidates T J.root J.third).card ≤ Fintype.card Ω ^ F.args.card ∧
        F.smaller.image f.w.e ∈ F.candidates T J.root J.third := by
  have hc := lower hz.pos
  obtain ⟨_,a,_,_⟩ := scale (depth z) (bound z)
  have cap := (FSize.large (by unfold ZScale.P; omega) hz.size).2.1
  have fit : B z+3 ≤ z^12 := by unfold ZScale.P at cap; unfold B; omega
  obtain ⟨F⟩ := failure (by omega : 0 < bound z) fit bad
  have big := lt_of_lt_of_le (pow_pos (by omega : 0 < bound z) _) F.drop.1
  refine ⟨F,F.small,F.outside,F.bits.1,F.bits.2,G.gain _ big,G.location hm le,?_⟩
  intro β _ Γ _ _ Q J T f
  exact ⟨mt (f.allows _ fit).mpr bad,by rw [Fintype.card_congr f.w.e]; exact F.count,
    F.cover f.aligned fit⟩

end OrbitData
end QIso.Geometry

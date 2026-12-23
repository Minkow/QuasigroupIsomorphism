import Quasigroup.ChartAlphabet
import Quasigroup.WordCover

/-! From small charts to the actual maximum minimizer and the covering
subgroup. The budget can be evaluated from the two-letter labels. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Geometry.Atlas
open Words Entropy Window Term
universe u v
variable {A : Type u} [DecidableEq A] [Zero A] [InvolutiveNeg A]
    {P : Atlas A} {p s : ℕ} (room : P.Room s) (hs : 2 ≤ s) (F : Axes P p)

theorem pair_rank (x y : A × A) :
    (rules room hs).pair x = (rules room hs).pair y ↔
      P.R.r {four x.1 x.2 (-y.1) (-y.2)} = 0 := by
  unfold Rules.pair
  rw [Rules.equal _ (by simp; omega) (by simp; omega)]
  change (toTest room (by omega)).Same _ _ ↔ _
  rw [Test.Same,opp_add,opp_singleton,opp_singleton]
  exact test_four room (by omega) _ _ _ _

variable [Fintype A]

include F in
theorem gap_label {L : Type v} (code : A × A → L)
    (read : ∀ x y, code x = code y ↔ P.R.r {four x.1 x.2 (-y.1) (-y.2)} = 0) :
    (rules room hs).gap = logValues code - Real.logb 2 (Fintype.card A) := by
  have h : logValues (rules room hs).pair = logValues code :=
    equal_count (fun i j => (pair_rank room hs i j).trans (read i j).symm)
  unfold Rules.gap
  rw [← (alphabet room hs F).pairs hs]
  exact congrArg (· - Real.logb 2 (Fintype.card A)) h

variable [Fact p.Prime]

include F in
theorem selector (fit : 2^60 * budget p (rules room hs).gap ≤ s) :
    let R := rules room hs
    let r := limit p R.gap
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Finite V) (T : Table R V r),
      T.Greatest ∧ (∀ v : V, p • v = 0) ∧ T.Generated ∧
      T.price ≤ 5*(r:ℝ)/32 ∧ |logOrder V - Real.logb 2 (Fintype.card A)| ≤ T.price ∧
      logValues T.block ≤ T.price + R.gap ∧
      ∃ (U : Type u) (_ : AddCommGroup U) (_ : Finite U) (D : Table R U r),
        D.Inside T ∧ D.Generated ∧ (∀ u : U, p • u = 0) ∧
        Real.logb 2 (Fintype.card A) - r ≤ logOrder U ∧
        logOrder U ≤ Real.logb 2 (Fintype.card A) ∧ logValues D.block ≤ r := by
  let B := alphabet room hs F
  obtain ⟨V,g,f,T,greatest,hp,gen,price,dist,blocks⟩ := B.canonical fit
  exact ⟨V,g,f,T,greatest,hp,gen,price,dist,blocks,B.cover_inside fit T hp price⟩

end QIso.Geometry.Atlas

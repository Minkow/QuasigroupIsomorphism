import Quasigroup.QuadCutoff

/-! Generate a predictor directly from retained scalar tables. No extra phases, choice of basis, or separate coherence assertion occur among the hypotheses. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]
namespace Predictor
variable {Γ : Set (Pair n G)} {k : ℕ}
variable {M : AddSubgroup (Form G)}
variable {r ρ ε : ℝ} {bad : G → Prop}
  (m : Γ ⊆ valid n M) (safe : Clean Γ (slots M))

structure Bounds (M : AddSubgroup (Form G)) (bad : G → Prop) (r ρ ε : ℝ) : Prop where
  transposes : transposeClosed M
  rank : IsLarge M r
  nr : 0 ≤ r
  ne : 0 ≤ ε
  error : Fintype.card M * r ≤ ρ
  skew : r^2 ≤ (4*ρ^2)^4
  total : density bad + ((1+3*Fintype.card M)*ρ)^2 + Fintype.card M*(4*ρ^2) ≤ ε^8

theorem binary_error [Module (ZMod n) G] (I : Type v) [Fintype I] [DecidableEq I]
    (good : Regular n M) (a : Bounds M bad r ρ ε) (u : G → Bool)
    (captured : Captured M bad (liftR (bit u)) ρ)
    (saved : Retains Γ M (liftR (bit u)) ρ)
    (few : (univ.image (pattern (I := I) u)).card < 2 ^ (Fintype.card I ^ 3)) :
    (mean (fun x => if majority (generate m safe).readout u x ≠ u x
      then (1:ℝ) else 0)) ^ (Fintype.card I ^ 3) ≤ (Fintype.card I:ℝ)^3 * ε := by
  let D := generate m safe
  have c : (Fintype.card D.Value:ℝ) ≤ Fintype.card M := Nat.cast_le.mpr D.card
  have rho := (mul_nonneg (Nat.cast_nonneg _) a.nr).trans a.error
  refine colour_error I D.readout u (fun B : M => B.val) bad D.tuple r ρ ε
    ?_ ?_ ?_ a.nr ((mul_le_mul_of_nonneg_right c a.nr).trans a.error) a.skew ?_
    D.evaluate ?_ D.separate ?_ few a.ne ?_
  · rw [listing]
    exact fun _ h _ g => M.sub_mem h g
  · rw [listing]
    exact fun j => a.transposes _ j.property
  · rw [listing]
    exact a.rank
  · exact fun x e ξ f => captured x e ξ (fun B v => f ⟨B,v⟩)
  · rw [listing]
    exact D.polar
  · rw [listing]
    exact cutoff m safe (represent M good) saved
  apply le_trans _ a.total
  gcongr

end Predictor

end QIso.Fourier


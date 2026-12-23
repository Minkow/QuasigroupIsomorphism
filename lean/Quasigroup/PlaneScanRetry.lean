import Quasigroup.PlaneScanActual

/-! Retry without the provisional quadratic filter only if the filtered peel fails. On marked input the first peel is complete. On unmarked input either successful peel suffices. -/
set_option autoImplicit false
namespace QIso.PlaneScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)
open Parabolic
variable {Y Z : Type v} [AddCommGroup Y] [AddCommGroup Z]
    {K : Type v} [Field K] [Module K Y] [Module K Z] {ρ : G →* AddAut Y}
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Z)
    (j : Z →+ D.V) (L : List D.V) {n : ℕ}
variable {D B U M c O j L} {x y : Z} (g : Good O x y)

variable [Finite K] [Finite Z]

theorem retry (h : View D B M c O j D.table.entries)
    (a : O.marked = true → ∀ x, U (j x) = 0 ↔ O.q x = 0)
    (r : n ≤ (finrank K Z - 3)/2) :
    (∃ C : Polar.Chart O n, Exact D M c O j C (chart D B U n)) ∧
    (chart D B U n).length = D.q^(2*n) := by
  have s : Sound D U O j := by
    intro x t
    cases b : O.marked with
    | false => rw [(O.plain b).1]; rfl
    | true => exact (a b x).mp t
  cases k : peel D B U n D.table.entries with
  | some R =>
    simp only [chart,k]
    exact actual h s k
  | none =>
    have b : O.marked = false := by
      apply Bool.eq_false_iff.mpr
      intro f
      obtain ⟨_,t⟩ := produce h s (fun x => (a f x).mpr) r
      rw [k] at t
      contradiction
    have w : Sound D 0 O j := fun _ _ => by rw [(O.plain b).1]; rfl
    obtain ⟨R,t⟩ := produce h w (fun _ _ => rfl) r
    simp only [chart,k,t,Option.getD_some]
    exact actual h w t

end QIso.PlaneScan


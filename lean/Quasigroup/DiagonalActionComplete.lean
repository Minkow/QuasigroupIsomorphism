import Quasigroup.DiagonalActionExit

/-! A single joint application to all pullbacks. Either the original action has one refinement with small lists, or the compressed output is its complete transporter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}
variable [Fintype I]
open Numbering.Paper
open Glue Schreier
variable {Z : Type z} [MulAction (Changes A) X] (c e : X → Z)

variable [Finite X] {b : ℝ} (h : Space A (Nat.card X) a b)
include h

theorem admissible (g : Changes A) (m : reduced A (ScalarOrbit.Matches c e) g) :
    permits A (classes A) (color A a c) (target A e a) g := by
  obtain ⟨f,j,rfl⟩ := m
  refine ⟨determinant A f,mem_univ _,(local_test A c e h _ _ (normalized A h f)).mpr ?_⟩
  rw [normalize,mul_inv_cancel_left]
  exact j

theorem complete (ρ : Restriction.Enough d) (q : Panel.Range W T d η ζ)
    (len : Fintype.card I * 2 * (a+1) ≤ T)
    (size : Bound A W d n η) (base : n ≤ 2^T) (sq : Squarefree n)
    (card : Nat.card (Tuple A) ≤ 2^d) :
    Refine A d η ζ (ScalarOrbit.Matches c e) ∨
      ∃ U, Plan A c e T d n a (lengthCap η) U ∧
        (tuples A a).length ≤ 2^(d*(2*(a+1))) ∧
        (branches A n U).length ≤ 2^(W*Fintype.card I) ∧
        (reply (solve A n U)).Correct (ScalarOrbit.Matches c e) ∧
        ∀ g L, solve A n U = some (g,L) → L.length ≤ d^2 := by
  rcases shared A (classes A) (color A a c) (target A e a) ρ q (class_quota A q len size)
    len size base sq with u|⟨U,p⟩
  · exact Or.inl (restore_exit A u (admissible A c e h))
  refine Or.inr ⟨U,p,?_,branch_count A size U,solve_ok A c e h p,fun _ _ => compressed A U card⟩
  rw [total,pow_mul 2 d]
  exact Nat.pow_le_pow_left card _

end QIso.DiagonalAction


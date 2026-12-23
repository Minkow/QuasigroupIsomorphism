import Quasigroup.CorrectWinner

/-! Even malformed target tables induce equivariant scores. The fallback on abstention is the observed color. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]

variable {X : Type u} [AddCommGroup X] [Module (ZMod n) X]
  {Y : Type v} [AddCommGroup Y] [Module (ZMod n) Y]
  {Z : Type w}

open Fourier Energy
variable [Fintype X] {F P : X → Z} {z : Z}
variable (sq : Squarefree n) (u : Long n r k)
variable [Fintype Y] {G : Y → Z} (e : X ≃+ Y) (same : ∀ x, G (e x) = F x)

include same

omit [Fintype X] [Fintype Y] in
theorem follows (a : Address n r) (B : Fin r → X) (x : X) :
    G (e x+sample a (fun i => e (B i))) = F (x+sample a B) := by
  rw [← transport,← map_add,same]

theorem stable (x : X) (z : Z) :
    Wins n r k G (e x) z ↔ Wins n r k F x z := by
  have h : density (supports (r := r) n k F x z) =
      density (supports (r := r) n k G (e x) z) := by
    apply mean_equiv (Equiv.piCongrRight fun _ : Fin r => e.toEquiv)
    intro B
    have b : supports n k G (e x) z (fun i => e (B i)) = supports n k F x z B := by
      unfold supports
      rw [show (fun a : Address n r => G (e x+sample a (fun i => e (B i)))) =
        (fun a => F (x+sample a B)) from funext fun a => follows e same a B x]
    change tag _ = tag (supports n k G (e x) z (fun i => e (B i)))
    rw [b]
  rw [Wins,Wins,Most,Most,h]

theorem natural (x : X) : recover n r k G (e x) = recover n r k F x := by
  have t : Wins n r k G (e x) = Wins n r k F x :=
    funext fun z => propext (stable e same x z)
  simp only [recover,t,same]

end QIso.Correct


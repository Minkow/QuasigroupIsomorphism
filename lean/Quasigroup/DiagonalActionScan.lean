import Quasigroup.DiagonalActionFilter

/-! Executable kernel restriction with an explicit membership test and capacity. Instantiating these two arguments gives exactly the abstract return step. -/
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}
open Short Glue Schreier

variable {G : Type u} [Group G] {D : Type v} [Group D]

def scan (t : G → Bool) (cap : ℕ) : State G → State G
  | none => none
  | some (r,S) => Records.shift r (findState S t (fun g => t (r*g)) cap)

theorem scan_ok (f : G →* D) (t : G → Bool) (b : ℕ)
    (valid : ∀ g, t g = true ↔ f g = 1) (cap : b = Nat.card D) : scan t b = retain f := by
  have e : t = fun g => decide (f g = 1) := by
    ext g
    apply Bool.eq_iff_iff.mpr
    exact (valid g).trans decide_eq_true_iff.symm
  subst t b
  funext s
  match s with
  | none => rfl
  | some (r,S) => rfl

end QIso.DiagonalAction


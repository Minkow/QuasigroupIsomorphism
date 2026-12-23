import Quasigroup.DiagonalActionCount
import Quasigroup.StateTest
import Quasigroup.RecordProcedures

/-! Intersect any returned coset with the kernel of a homomorphism by a single orbit search. The alphabet size is the order of the codomain. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}
open Short Glue Schreier

variable {G : Type u} [Group G] {D : Type v} [Group D] [Finite D] (f : G →* D)

def retain : State G → State G
  | none => none
  | some (r,S) =>
    Records.shift r (findState S (fun g => decide (f g = 1))
      (fun g => decide (f (r*g) = 1)) (Nat.card D))

theorem capacity (H : Subgroup G) : Small H f.ker (Nat.card D) := by
  refine by_values f le_rfl ?_
  intro x _ t _ h
  rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]

theorem retained (s : State G) (g : G) :
    (reply (retain f s)).denotes g ↔ (reply s).denotes g ∧ f g = 1 := by
  match s with
  | none => exact ⟨False.elim,And.left⟩
  | some (r,S) =>
    have t := findState_correct S (fun g => decide (f g = 1))
      (fun g => decide (f (r*g) = 1)) (Nat.card D)
      (P := fun x => f (r*x) = 1)
      (fun _ => decide_eq_true_iff) (fun _ _ => decide_eq_true_iff) (by
        intro y _ h x _
        rw [MonoidHom.mem_ker,show y⁻¹*x=(r*y)⁻¹*(r*x) by group,map_mul f _ (r*x),map_inv,h,
          inv_one,one_mul]) (capacity f _)
    rw [retain,Records.shift_eq,← t]
    dsimp only
    rw [mul_inv_cancel_left]
    exact Iff.rfl

theorem raw_bound {S : List G} :
    (raw (fun g => decide (f g = 1)) S
      (tour (fun g => decide (f g = 1)) S (Nat.card D))).length ≤ 2*S.length*Nat.card D := by
  have u := capacity f (groupOf S)
  have c := (closed (test := fun g => decide (f g = 1)) (fun _ => decide_eq_true_iff) u).1
  rw [raw_count]
  exact Nat.mul_le_mul_left _ (u _ c.inside c.unique)

end QIso.DiagonalAction


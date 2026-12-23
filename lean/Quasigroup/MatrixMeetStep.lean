import Quasigroup.MatrixMeetLifts

/-! After every successful comparison take the full preimage in the current subgroup. The next comparison uses the new coset representative. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Carry BlockTest Tensor Gluing Short Schreier Glue
universe u v w z
open Wiring
variable {I : Type v} (A : I → Axis.{u})
attribute [local instance] double
variable {d : ℕ}
variable [Fintype I] (T : ∀ i, Solver (A i))

def target (i : I) (r : Both A) := (r.1 i)⁻¹ * r.2 i

omit [Fintype I] in
theorem target_iff (i : I) (r g : Both A) :
    (atSlot A i (r⁻¹*g)).1 * (atSlot A i (r⁻¹*g)).2⁻¹ = target A i r ↔ g.1 i = g.2 i := by
  change (r.1 i)⁻¹ * g.1 i * ((r.2 i)⁻¹ * g.2 i)⁻¹ = (r.1 i)⁻¹ * r.2 i ↔ _
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_right_inj,←mul_assoc,mul_eq_right,mul_inv_eq_one]

def compare (i : I) (r : Both A) (S : List (Both A)) :=
  project (A i) (T i) (S.map (atSlot A i)) (target A i r)

def full (i : I) (r : Both A) (S : List (Both A)) :=
  Records.shift r ((lifts A i S).pull (compare A T i r S))

theorem full_iff (i : I) (r : Both A) (S : List (Both A)) (g : Both A) :
    (reply (full A T i r S)).denotes g ↔ g ∈ coset r (groupOf S) ∧ g.1 i = g.2 i := by
  have e := (lifts_ok A i S).shifted (P := fun x => x.1*x.2⁻¹ = target A i r) r
    (projected _ (T i) (S.map (atSlot A i)) (target A i r))
  exact (e g).symm.trans (and_congr_right fun _ => target_iff A i r g)

def check := Sims.member (G := Both A) (base A) (Nat.card (Globe A))

theorem check_ok (g : Both A) (S : List (Both A)) :
    check A g S = true ↔ g ∈ groupOf S :=
  Sims.decides le_rfl (base_ok _) _ _

def step (i : I) : State (Both A) → State (Both A)
  | none => none
  | some (r,S) => Soluble.shrink (check A) (full A T i r S)

theorem step_iff (i : I) (s : State (Both A)) (g : Both A) :
    (reply (step A T i s)).denotes g ↔ (reply s).denotes g ∧ g.1 i = g.2 i := by
  match s with
  | none => exact ⟨False.elim,And.left⟩
  | some (r,S) =>
    rw [step,Soluble.shrink_eq (check_ok A),full_iff]
    rfl

end QIso.MatrixMeet


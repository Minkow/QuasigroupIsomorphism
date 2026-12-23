import Quasigroup.MatrixMeetRectangle
import Quasigroup.PartialTransport

/-! A computable local filter, parameterized by the solver on the joint projection. Neither factor need be surjective. -/
set_option autoImplicit false
namespace QIso.JointFilter
open Short Schreier Glue
universe u v w z
variable {G : Type u} [Group G] {H : Type v} [Group H] {I : Type w}

abbrev Double (G : Type*) := G × G

def project (π : G →* H) : Double G →* Double H where
  toFun g := (π g.1,π g.2)
  map_one' := Prod.ext (map_one _) (map_one _)
  map_mul' _ _ := Prod.ext (map_mul _ _ _) (map_mul _ _ _)

abbrev Solver (H : Type*) := List (Double H) → H → State (Double H)
abbrev Lifts (G H : Type*) := List (Double G) → Sims.Lifter (Double G) (Double H)
abbrev Test (G : Type*) := Double G → List (Double G) → Bool

def Good (solve : Solver H) := ∀ S w, (reply (solve S w)).Correct
  (fun g => g ∈ groupOf S ∧ g.1*g.2⁻¹ = w)

variable (π : G →* H) (up : Lifts G H) (solve : Solver H) (test : Test G)

def visit : State (Double G) → State (Double G)
  | none => none
  | some (r,S) =>
    let t := solve (S.map (project π)) ((π r.1)⁻¹ * π r.2)
    Soluble.shrink test (Records.shift r ((up S).pull t))

theorem visit_iff (ok : ∀ S, Sims.Exact (up S) (project π) S) (good : Good solve)
    (decides : ∀ g S, test g S = true ↔ g ∈ groupOf S) (s : State (Double G)) (g : Double G) :
    (reply (visit π up solve test s)).denotes g ↔
      (reply s).denotes g ∧ π g.1 = π g.2 := by
  match s with
  | none => exact ⟨False.elim,And.left⟩
  | some (r,S) =>
    have h := (ok S).shifted (P := fun q => q.1*q.2⁻¹ = (π r.1)⁻¹ * π r.2) r
      (good _ _)
    rw [visit,Soluble.shrink_eq decides,←h]
    change (_ ∧ π (r.1⁻¹*g.1) * (π (r.2⁻¹*g.2))⁻¹ = (π r.1)⁻¹*π r.2) ↔ _
    rw [map_mul,map_inv,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,mul_right_inj,
      ←mul_assoc,mul_eq_right,mul_inv_eq_one]
    rfl

end QIso.JointFilter


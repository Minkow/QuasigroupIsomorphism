import Quasigroup.AxisScaleGuide
import Quasigroup.AxisPlanSupply

/-! Use the geometry of the actual alignment for every coefficient prime. The matching index set can be empty. In that case the active solver is never invoked. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open SliceLift AxisProduct
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts Isolation QuotientScan
universe u v w
variable {G : Type u} [Group G] [Finite G] {I : Type u} [Fintype I]
    {c d z B m j p : ℕ} (D : I → Input G)
    (P : Parameters c d z 2 B) (large : 256*(allowance B z + 1)^3 < B*d^2)
    (win : Window d z B) (facts : ClassicalFacts.{u,u,u} c)
    (vol : PrimeCuts.volume D ≤ 2^(2*d)) (size : Nat.card G ≤ 2^(B*d^2))
    {Y : Type w} [MulAction G Y] [Finite Y] {U : List Y}
    (base : Sims.Base (⊤ : Subgroup G) U) (pts : Nat.card Y ≤ 2^m)
    (room : 4*(2*d) ≤ m) (pos : 0 < m)
    (Z : QuotientScan.Result G) (w : ResidualScan.Separated D Z d z 2)
    {X : Type u} [Finite X] [Fact p.Prime] (σ : G →* Equiv.Perm X)
    (bound : Nat.card X ≤ 2^j) (hp : p ≤ 2^j) (fit : 2*d ≤ j) (jp : 0 < j) (width : z*m ≤ j)
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 21800
set_option synthInstance.maxHeartbeats 460000

def localProgram {member : Z.J → List Z.J → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S) :
    Paid (σ.comp Z.J.subtype) p d (B*d^2) (losses z) (2^(112*j)) (2^(22*j)) := by
  have cap := (Nat.card_le_card_of_injective _ Z.J.subtype_injective).trans size
  let E := w.alignment.rowsAt
  let e := w.alignment.iso
  letI := aligned_soluble e w
  have h := chart e P cap
  let A := AxisPlan.actual D E P large (SliceLift.aligned e) h
  let T := AxisPlan.geometry (p := p) h A (AxisPlan.posAt D E) (AxisPlan.total D E vol)
    room pos (CutRouter.present e ok) (CutRouter.model e ok)
  let F := inheritTrack base pts Z.J.subtype Z.J.subtype_injective p
  exact priced (AxisPlan.design h A) large (σ.comp Z.J.subtype) ok bound T facts F jp
    le_rfl hp (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ fit)) win
    (prime_width P vol E) width

end QIso.AxisScale


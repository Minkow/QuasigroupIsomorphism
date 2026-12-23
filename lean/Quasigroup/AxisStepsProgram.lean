import Quasigroup.AxisStepsCore
import Quasigroup.SliceLiftReduction
import Quasigroup.SliceLiftTestPrice
import Quasigroup.VectorChainAccess

/-! The residual argument now requires a matrix solver only on genuine irreducible sections with a surviving row. A faithful base is inherited from the original group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisSteps
open SliceLift
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts Isolation QuotientScan
universe u v w
variable {G : Type u} [Group G] {I : Type u} [Fintype I] {D : I → Input G}
    {c d z L B m N : ℕ} {Z : QuotientScan.Result G}
    {E : ∀ i, (D i).Answer (rankCut d z)}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1860000

variable (D : I → Input G) (P : Parameters c d z L B)
    (large : 256*(allowance B z + 1)^3 < B*d^2)
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2650000

variable {Y : Type w} [MulAction G Y] [Finite Y] [DecidableEq Y] {U : List Y}
    (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
    (volume : PrimeCuts.volume D ≤ 2^(L*d))
def MatrixTask (m N : ℕ) :=
  ∀ {K : Type u} [Group K] [Finite K] (f : K →* G), Function.Injective f →
    ∀ (Z : QuotientScan.Result K) (w : ResidualScan.Separated (ResidualScan.restrict D f) Z d z L),
    ∀ member : Z.J → List Z.J → Bool, (∀ g T, member g T = true ↔ g ∈ groupOf T) →
    ∀ size : Nat.card Z.J ≤ 2^(B*d^2),
    ∀ {X : Type u} [Finite X], Nat.card X ≤ N →
    ∀ (τ : Z.J →* Equiv.Perm X) (p : ℕ) [Fact p.Prime], p ≤ m →
      ¬IsSolvable τ.range →
    ∀ E : ∀ i, ((ResidualScan.restrict D f) i).Answer (rankCut d z),
    ∀ h : Z.J = Isolation.joint (projections (ResidualScan.restrict D f) E),
    ∀ e : Z.data.view.range ≃*
      (∀ i : rows (ResidualScan.restrict D f) E, component (ResidualScan.restrict D f) E i.1 i.2),
    (∀ x : Z.J, e (Z.data.view.rangeRestrict x) =
      PrimeCuts.map (ResidualScan.restrict D f) E (Subgroup.inclusion h.le x)) →
    (∃ i, primeAt (ResidualScan.restrict D f) E i = p) →
    letI := aligned_soluble e w
    Fintype.card (rows (ResidualScan.restrict D f) E) ≤ L*z →
    Core (chart e P size) τ large p

def remaining (h : MatrixTask D P large m N) : Remaining D P large m N := by
  intro K _ _ f inj Z w member ok size X _ bound τ p _ small nonsol E eq e agree hit
  have count := rows_le P (D := ResidualScan.restrict D f) volume E
  letI := aligned_soluble e w
  letI := MulAction.compHom Y (f.comp Z.J.subtype)
  have low : Sims.Base (⊤ : Subgroup Z.J) U := by
    intro x _ a
    exact Z.J.subtype_injective (inj ((base (f x.val) (Subgroup.mem_top _) a).trans
      (map_one f).symm))
  have c := chart e P size
  let q : Core c τ large p := by
    intro M _ _ _ R irr tor pass quiet act comm
    exact h f inj Z w member ok size bound τ p small nonsol E eq e agree hit count
      R irr tor pass quiet act comm
  intro M _ _ _ R tor pass quiet act
  exact AxisSteps.active (Y := Y) (p := p) (U := U) c τ bound low deg large q R tor pass quiet act

def program (h : MatrixTask D P large m N) :
    ResidualScan.Hard D d z L m (B*d^2) N :=
  SliceLift.reduce D P large (remaining (Y := Y) (U := U) D P large base deg volume h)

end QIso.AxisSteps


import Quasigroup.AxisScaleProgram
import Quasigroup.AxisScaleLift

/-! One projection is sufficient for a single prime call. The restriction to the projection kernel is tested by the ambient base. -/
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
    {Y : Type w} [MulAction G Y] [Finite Y] [DecidableEq Y] (U : List Y)
    (base : Sims.Base (⊤ : Subgroup G) U) (pts : Nat.card Y ≤ 2^m)
    (room : 4*(2*d) ≤ m) (pos : 0 < m)
    {X : Type u} [Finite X] [Fact p.Prime] (σ : G →* Equiv.Perm X)
    (bound : Nat.card X ≤ 2^j) (hp : p ≤ 2^j) (fit : 2*d ≤ j) (jp : 0 < j) (width : z*m ≤ j)
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 21800
set_option synthInstance.maxHeartbeats 460000

def compile (r : SmallMove.Room c 2 d z)
    (distinct : Function.Injective (fun i => (D i).p))
    (old : IsSolvable (start D)) (S : List G) (gen : groupOf S = ⊤) :
    Paid σ p d (B*d^2) (losses z) (2^(2*2*d^2/z)*2^(112*j)) (2^(22*j)) := by
  let A : ∀ i, Deck (D i).V := fun _ => ResidualScan.allPoints _
  let O := ResidualScan.allPoints I
  let Z := QuotientScan.compile D A S gen O U (2^m) d z 2 r facts.primitive vol base pts
  have w := ResidualScan.compile_ok D A O r facts.primitive vol P distinct old size U base pts S gen
  have ok := Sims.decides pts base
  let g := localProgram D P large win facts vol size base pts room pos Z w σ bound hp fit jp width
    (Sims.member_subtype ok Z.J)
  exact lift ok (fun x => ok x Z.lists.2) w.index g

end QIso.AxisScale


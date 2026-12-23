import Quasigroup.RowScanPlanner
import Quasigroup.FlagScanEntry

/-! The same degree cap controls simultaneous lifting to the flag image and a single block. The first traversal uses this very bundle, without reconstructing its layouts. -/
set_option autoImplicit false
namespace QIso.RowScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
variable {p d l c : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
    {G : Type u} [Group G] [Finite G] [DistribMulAction G V]
    (A : Deck V) (S : List G) (gen : groupOf S = ⊤)
    (E : Equipped p G V) (P : Planner.{u} p)
    (f : Function.Injective (SmallSlot.action G V)) (law : PrimitiveLaw.{u,u,u} p c)
    (cheap : needed c A.vectors.length ≤ l^2/2) (large : 8*A.vectors.length ≤ l^2/2)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
local instance actOn : MulAction E.flag.W E.Points := E.motion
local instance decOn : DecidableEq E.Points := E.eqPoints
local instance finiteProbes : Finite E.Points := E.pointsFinite

variable (Z : Bundle p E.flag.W) (vol : ∑ i, (Z.F.Q i).a ≤ A.vectors.length)

omit [Finite G] in
include vol in
theorem degree (i : Z.I) : Nat.card (Z.F.Q i).X + Nat.card E.Points ≤
    2*p^A.vectors.length := by
  rw [two_mul,(Z.axes i).order p,(Z.axes i).length p]
  exact Nat.add_le_add (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Z.F.dimension vol i))
    (E.degree.trans_eq (by rw [A.length p]))

def initial (l : ℕ) : List G :=
  let a := A.vectors.length
  Z.collect E.probes A S E.flag.changeGroup (2*p^a) a l ((p.log2+1)*a^2)

include vol f gen law cheap large
theorem initial_exact : groupOf (initial A S E Z l) =
    (Family.large E.flag.W p l).comap E.flag.changeGroup := by
  letI := A.present
  exact (Bundle.collect_exact Z E.probes A S E.flag.changeGroup gen E.flag.full
    (A.base f p) E.probes_base (E.bound A) vol law cheap large
    (A.bits f p) (E.flag.kernel_eq f)).1.trans (E.flag.intrinsic f l).symm

end QIso.RowScan


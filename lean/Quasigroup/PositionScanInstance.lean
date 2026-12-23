import Quasigroup.PositionScanBatch
import Quasigroup.PositionScanExponent
import Quasigroup.PositionScanAttached

/-! Package the objects needed to execute and count a comparison. The numerical assumptions are propositions and the representation is data. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open TerminalScan VectorChain VectorModel Short Shifts PrimeCuts
universe u v
variable {G : Type u} [Group G] [Finite G]
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y]
    {c d z L B H : ℕ} {Z : KernelScan.Output G} {U : List Y} {T : Stage G}
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

structure Instance (c d z L B H : ℕ) (Z : KernelScan.Output G) (U : List Y) (T : Stage G) where
  deg : Nat.card Y ≤ 2^(H*d)
  base : Sims.Base (⊤ : Subgroup G) U
  ac : Access Z (B*d^2) (2^(2*L*d^2/z)) (recursion L B z) (2^(L*d))
  chart : Charts Z.cut.data.view.range (2^(height L B (scale L H) d z))
    (L*d) (arity (slope L B (scale L H) z))
  limit : footprint G (2^(H*d)) (recursion L B z) T.board.degree ≤
    2^(height L B (scale L H) d z)
  params : Parameters c d z L B
  win : Space d z L B (scale L H)
  mass : Nat.card G ≤ 2^(B*d^2)

namespace Instance

variable (i : Instance c d z L B H Z U T)

abbrev Data := Tasks i.deg i.base (by positivity) i.ac T i.chart i.limit

abbrev Prime (Z : KernelScan.Output G) (d z L B H : ℕ) (T : Stage G) :=
  Adic.Policy Z.cut.J (B*d^2) (2^(H*d))
    (footprint G (2^(H*d)) (recursion L B z) T.board.degree)

def defaultData : i.Data := sample i.deg i.base (by positivity) i.ac T i.chart i.limit

def direct (deg : Nat.card Y ≤ 2^(H*d)) (base : Sims.Base (⊤ : Subgroup G) U)
    (Z : KernelScan.Output G) (z L B : ℕ) (T : Stage G) : Prime Z d z L B H T :=
  Adic.fullSearch (Sims.decides deg (cutBase base Z.cut.J))

def run (data : i.Data) (pol : Prime Z d z L B H T) :=
  runAll i.deg i.base (by positivity) i.ac T i.chart i.limit data i.mass pol

end Instance

end QIso.PositionScan


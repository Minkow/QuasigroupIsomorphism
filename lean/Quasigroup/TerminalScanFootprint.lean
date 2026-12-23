import Quasigroup.TerminalScanLeafWork
import Quasigroup.PrimeCutsPrimeList
import Quasigroup.PrimeCutsRoom

/-! Translate the exact degree cap into the exponent used by the small-index argument. The representation degree and the order of the group have different bounds. -/
set_option autoImplicit false
namespace QIso.TerminalScan
open Short Shifts VectorModel Separation
universe u v w
variable {G C : Type u} [Group G] [Group C] {D : Subgroup G} [D.Normal]
    {π : G →* C} {back : C → G} {T : List G} {B : Board G}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 150000

open VectorChain FlagScan Subgroup Isolation
variable {Z : KernelScan.Output G} {b r p n m : ℕ}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y}
    (sz : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U) (pos : 0 < m)
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000

open PrimeCuts
variable [Finite G] {H c d z L R : ℕ} (P : Parameters c d z L R)
    (card : Nat.card G ≤ 2^(R*d^2)) (A : Stage G) (small : A.board.degree ≤ 2^(H*d))
    (deg : m ≤ 2^(H*d))
include P card small deg

omit [Finite Y] [DecidableEq Y] in
theorem bound :
    footprint G m (recursion L R z) A.board.degree ≤ 2^(height L R (scale L H) d z) := by
  have a := order_weight P card A.board small
  unfold PrimeCuts.height
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((Nat.add_le_add_left (Nat.mul_le_mul_left _ deg)
    (1+A.board.degree)).trans a) _

include sz base pos in
theorem limit (a : Access Z b r (recursion L R z) n) (g : G) :
    let F := branchAt sz base pos a.toReady A g
    F.last.board.degree ≤ 2^(height L R (scale L H) d z) :=
  (VectorChain.size sz base pos a.toReady A g).trans (bound P card A small deg)

end QIso.TerminalScan


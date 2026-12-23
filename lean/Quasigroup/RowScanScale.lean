import Quasigroup.RowScanLocal
import Quasigroup.FlagScanInput
import Quasigroup.FlagScanScaled

/-! Specialize to a projected action at the table parameters. The dimension in the returned statement is the one on the original input. -/
set_option autoImplicit false
namespace QIso.RowScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
open SmallMove PrimeCuts
variable {G : Type u} [Group G] [Finite G] {c d z L : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable (P : ∀ p : ℕ, ∀ [Fact p.Prime], Planner.{u} p)
    (r : Room c L d z) (law : PrimitiveInput.{u} c)

variable (D : Input G) (A : Deck D.V) (S : List G) (gen : groupOf S = ⊤)
    (mass : D.p^D.d ≤ 2^(L*d))
include r mass

omit [Finite G] in
theorem room_for :
    needed c A.vectors.length ≤ (rankCut d z)^2/2 ∧
    8*A.vectors.length ≤ (rankCut d z)^2/2 := by
  rw [A.length D.p]
  apply block_room r.twice
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (Fact.out : D.p.Prime).two_le D.d).trans mass)

def run (d z : ℕ) (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (mass : D.p^D.d ≤ 2^(L*d)) : List D.X :=
  let h := room_for r D A mass
  localKeys A (S.map D.view) (flagOf D A S gen) (P D.p) (rankCut d z)
    (maps_all D S gen) D.faithful (law D.p) h.1 h.2

include gen law

theorem run_exact :
    let R := run P D A S gen d z r law mass
    (∃ M : D.Answer (rankCut d z), groupOf R = M.cut.domain) ∧
      2^R.length ≤ Nat.card D.X := by
  have h := room_for r D A mass
  have t := local_exact A _ (maps_all D S gen) (flagOf D A S gen) (P D.p)
    D.faithful (law D.p) h.1 h.2 (le_trans (by decide : 19 ≤ 43) r.first.high)
  let R := run P D A S gen d z r law mass
  have u : ∃ M : WideCut D.X D.p A.vectors.length (rankCut d z), groupOf R = M.cut.domain :=
    t.1
  rw [A.length D.p] at u
  exact ⟨u,t.2⟩

end QIso.RowScan


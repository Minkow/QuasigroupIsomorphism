import Quasigroup.NameBoardWindow

/-! Use the larger degree in the very same grouped comparison. This keeps the digit log and output-length bounds for the board actually passed to the solver. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameBoard
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 17500
set_option synthInstance.maxHeartbeats 350000

open VectorModel FlagScan
variable [Finite G] {I : Type u} [Fintype I]
    {Y : Type u} [MulAction G Y] [Finite Y] [DecidableEq Y]
    (win : Ready n c ε) (law : Laws.{u} c)
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 510000
set_option synthInstance.maxSize 18500

def compare (D : I → Input G) (S : List G) (gen : groupOf S = ⊤)
    (U : List Y) (W : Board G) (vol : PrimeCuts.volume D ≤ 2^(2*costLog n))
    (sep : Function.Injective (fun i => (D i).p)) (sol : IsSolvable (start D))
    (small : Nat.card (start D) ≤ 2^(6*costLog n^2))
    (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ limit n ε) (bs : W.degree ≤ limit n ε) :
    Result W n c ε := by
  let A : ∀ i, Deck (D i).V := fun _ => ResidualScan.allPoints _
  let O := ResidualScan.allPoints I
  let T : Stage G := ⟨W,ResidualScan.allPoints W.X⟩
  let h := law.classicalGroups
  have contract := ShearBill.at_order (H := width n ε) win.core.big win.setup (by decide) D A S gen O U T h vol
    sep sol small base deg bs win.group_fits win.fits win.small law.permutation win.enough
  let i := contract.choose
  have wide := contract.choose_spec.choose
  have budget := contract.choose_spec.choose_spec
  let s := win.setup.localRoom
  let data := ShearPlan.data s h (Nat.le_add_left _ _) wide i
  let o := AxisPlan.receipt D A O s h vol sep sol i data wide
  let k := ShearBill.digits s h (Nat.le_add_left _ _) wide i
  let pol := CallCost.selected D A O s h vol sep sol i wide
  let p := DigitTrace.attachFees (CallCost.trackPolicy D A O s h vol sep sol i wide)
    (LayerBill.perDigit D A O s h vol sep sol i wide)
  let r := ShearBill.replay s h (Nat.le_add_left _ _) wide i pol p
  exact ⟨o,k,r,budget.1.1,budget.1.2.2.1,budget.2.1,budget.2.2.2.2.2⟩


end QIso.NameBoard


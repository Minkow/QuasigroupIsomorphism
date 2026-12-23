import Quasigroup.KnownBoardResult

/-! Instantiate the structural comparison on a restricted board. Only the representation and its numerical witnesses are chosen. The returned coset and the digit log are computed from the same instance. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open VectorModel FlagScan
variable [Finite G] {I : Type u} [Fintype I]
    {Y : Type u} [MulAction G Y] [Finite Y] [DecidableEq Y]
    (win : Window n c ε) (law : Laws.{u} c)
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 510000
set_option synthInstance.maxSize 18500

def compare (D : I → Input G) (S : List G) (gen : groupOf S = ⊤)
    (U : List Y) (W : Board G) (vol : PrimeCuts.volume D ≤ 2^(2*costLog n))
    (sep : Function.Injective (fun i => (D i).p)) (sol : IsSolvable (start D))
    (small : Nat.card (start D) ≤ 2^(6*costLog n^2))
    (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ 2^(6*costLog n)) (bs : W.degree ≤ 2^(6*costLog n)) :
    Result W n c ε := by
  let A : ∀ i, Deck (D i).V := fun _ => ResidualScan.allPoints _
  let O := ResidualScan.allPoints I
  let T : Stage G := ⟨W,ResidualScan.allPoints W.X⟩
  let h := law.classicalGroups
  have contract := ShearBill.at_order win.big win.setup (by decide) D A S gen O U T h vol
    sep sol small base deg bs (fits n ε) (fits n ε) win.small law.permutation win.enough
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

end QIso.KnownBoard


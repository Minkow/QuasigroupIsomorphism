import Quasigroup.ShearBillExponent
import Quasigroup.ShearBillMerge
import Quasigroup.ShearPlanOrder

/-! One grouped implementation and a joint log for both levels of the position comparison. The statement counts terminal units, digits, mixed charges, matrix invocations and inner counters. -/
noncomputable section
set_option autoImplicit false
namespace QIso.ShearBill
open DigitTrace CallCost
open AxisPlan
open PositionScan
open TerminalScan VectorChain VectorModel Short Shifts PrimeCuts
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
open FlagScan Finest SmallMove RootScan
universe u v
variable {G : Type u} [Group G] [Finite G] {Y : Type v} [MulAction G Y]
    [DecidableEq Y] [Finite Y] {I : Type u} [Fintype I]
    {K C n c L H j : ℕ} {ε : ℝ} (big : 2 ≤ n)
    (s : Setup K C c L n ε) (lp : 0 < L)
    (D : I → Input G) (A : ∀ i, Deck (D i).V) (S : List G) (gen : groupOf S = ⊤)
    (O : Deck I) (U : List Y) (T : Stage G)
    (facts : ClassicalFacts.{u,u,u} c)
    (vol : PrimeCuts.volume D ≤ 2^(L*costLog n))
    (distinct : Function.Injective (fun i => (D i).p)) (sol : IsSolvable (start D))
    (tiny : Nat.card (start D) ≤ 2^(j*costLog n^2))
    (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ 2^(H*costLog n)) (bs : T.board.degree ≤ 2^(H*costLog n))
    (group_cost : j+L^2 ≤ envelope K C (tableZ n ε) (costLog n))
    (position_cost : scale L H ≤ envelope K C (tableZ n ε) (costLog n))
set_option maxHeartbeats 3590000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 15200



set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 390000
include lp distinct sol tiny bs group_cost position_cost big
theorem at_order (sm : ε < margin C) (size : Factors.PrimitiveSize.{u})
    (ready : AxisPlan.Fits K C n ε) :
    let d := costLog n
    let z := tableZ n ε
    let B := j+L^2
    let Z := KernelScan.solve D A S gen O U (2^(H*d)) d z L B s.localRoom
      facts.primitive vol base deg
    ∃ i : Instance c d z L B H Z U T,
      ∃ wide : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2,
        let data := ShearPlan.data s.localRoom facts (Nat.le_add_left _ _) wide i
        let o := receipt D A O s.localRoom facts vol distinct sol i data wide
        let k := digits s.localRoom facts (Nat.le_add_left _ _) wide i
        let pol := selected D A O s.localRoom facts vol distinct sol i wide
        let g := attachFees (trackPolicy D A O s.localRoom facts vol distinct sol i wide)
          (LayerBill.perDigit D A O s.localRoom facts vol distinct sol i wide)
        let w := replay s.localRoom facts (Nat.le_add_left _ _) wide i pol g
        ResidualScan.Paid T n L B c ε o ∧ k ≤ available (L*d) * o.terminal ∧
          w.fees.length = k + o.digits ∧
          w.detail.requests ≤ w.fees.sum ∧
          w.detail.work ≤ 2^(22*units (L*d))*w.detail.requests ∧
          (total o.terminal w : ℝ) ≤ 2^(coefficient L c*(Real.logb 2 n)^((2:ℝ)-ε)) := by
  obtain ⟨i,wide,paid⟩ := AxisPlan.at_order big s lp D A S gen O U T facts vol
    distinct sol tiny base deg bs group_cost position_cost sm size ready
  refine ⟨i,wide,?_⟩
  intro data o k pol g w
  have bound := digit_limit s.localRoom facts (Nat.le_add_left _ _) wide i pol
  have old := (i.capped data pol size facts.primitive).2.2
  exact ⟨paid data,bound,w.length,w.detail.fits,w.detail.limit,
    scaled big lp sm s.budget i.chart.price.room bound old w⟩

end QIso.ShearBill


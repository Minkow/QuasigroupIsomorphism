import Quasigroup.DigitTraceOrder
import Quasigroup.DigitTraceWork
import Quasigroup.DigitTraceExponent

/-! Total count of terminal comparisons, visited digits, mixed charges, actual matrix invocations and inner units on the very same receipt. Structural inputs are retained. -/
noncomputable section
set_option autoImplicit false
namespace QIso.DigitTrace
open CallCost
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



include lp distinct sol tiny bs group_cost position_cost big
theorem nested_at_order (sm : ε < margin C) (size : Factors.PrimitiveSize.{u})
    (ready : AxisPlan.Fits K C n ε) :
    let d := costLog n
    let z := tableZ n ε
    let B := j+L^2
    let Z := KernelScan.solve D A S gen O U (2^(H*d)) d z L B s.localRoom
      facts.primitive vol base deg
    ∃ i : Instance c d z L B H Z U T,
      ∃ wide : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2,
        ∀ data : i.Data,
          let o := receipt D A O s.localRoom facts vol distinct sol i data wide
          let L₀ := actual D A O s.localRoom facts vol distinct sol i data wide
          ResidualScan.Paid T n L B c ε o ∧ L₀.fees.length = o.digits ∧
            L₀.detail.requests ≤ L₀.fees.sum ∧
            L₀.detail.work ≤ 2^(22*units (L*d))*L₀.detail.requests ∧
            ((o.terminal + o.digits + L₀.fees.sum + L₀.detail.requests + L₀.detail.work : ℕ):ℝ) ≤
              2^(coefficient L c*(Real.logb 2 n)^((2:ℝ)-ε)) := by
  obtain ⟨i,wide,priced⟩ := DigitTrace.at_order big s lp D A S gen O U T facts vol distinct sol tiny
    base deg bs group_cost position_cost sm size ready
  refine ⟨i,wide,?_⟩
  intro data o L₀
  have pos := positive i.params
  exact ⟨(priced data).1,L₀.length,L₀.detail.fits,L₀.detail.limit,
    scaled big lp sm (priced data).2.2 (L₀.factor (pos.trans_le (linear pos)) _)⟩

end QIso.DigitTrace


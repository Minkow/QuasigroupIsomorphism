import Quasigroup.ResidualScanUse
import Quasigroup.PositionScanScale

/-! One outer cut and at most one additional index for each digit request. This estimate includes a reserve for restricted calls but does not bound the internals of their solvers. -/
noncomputable section
set_option autoImplicit false
namespace QIso.ResidualScan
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
    (law : PrimitiveInput.{u} c)
    (vol : PrimeCuts.volume D ≤ 2^(L*costLog n))
    (distinct : Function.Injective (fun i => (D i).p)) (sol : IsSolvable (start D))
    (tiny : Nat.card (start D) ≤ 2^(j*costLog n^2))
    (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ 2^(H*costLog n)) (bs : T.board.degree ≤ 2^(H*costLog n))
    (group_cost : j+L^2 ≤ envelope K C (tableZ n ε) (costLog n))
    (position_cost : scale L H ≤ envelope K C (tableZ n ε) (costLog n))
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 8192

def Paid (T : Stage G) (n L B c : ℕ) (ε : ℝ) (o : Receipt G) : Prop :=
  (Schreier.reply o.answer).Correct T.board.Match ∧
  (o.answer = none ↔ ¬∃ g, T.board.Match g) ∧
  (∀ g M, o.answer = some (g,M) → M.length ≤ B*costLog n^2) ∧
  (o.allowance (2^(2*L*costLog n^2/tableZ n ε)):ℝ) ≤
    2^(PositionScan.extra L c*(Real.logb 2 n)^((2:ℝ)-ε))

include lp distinct sol tiny bs group_cost position_cost big
theorem price (sm : ε < margin C) (size : Factors.PrimitiveSize.{u}) :
    let d := costLog n
    let z := tableZ n ε
    let B := j+L^2
    let Z := KernelScan.solve D A S gen O U (2^(H*d)) d z L B s.localRoom law vol base deg
    ∃ i : Instance c d z L B H Z U T,
      ∀ data : i.Data, ∀ q : Methods D d z L B H T,
        Paid T n L B c ε (program D A O s.localRoom law vol distinct sol i data q) := by
  obtain ⟨i,_⟩ := PositionScan.at_order big s lp D A S gen O U T law vol distinct sol tiny base
    deg bs group_cost position_cost sm size
  refine ⟨i,fun data q => ?_⟩
  have e := accounted D A O s.localRoom law vol distinct sol i data q size
  exact ⟨e.1,e.2.1,e.2.2.1,expansion_bound big lp sm s.budget e.2.2.2⟩

end QIso.ResidualScan


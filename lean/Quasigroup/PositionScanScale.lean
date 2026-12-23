import Quasigroup.PositionScanReady
import Quasigroup.PositionScanPriced
import Quasigroup.RootScanScale

/-! Start at prime actions and a faithful base. The reference solvers witness the nonemptiness of the two solver interfaces. The same estimate holds for every replacement that satisfies their specifications. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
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

include lp distinct sol tiny bs group_cost position_cost big
theorem at_order (sm : ε < margin C) (size : Factors.PrimitiveSize.{u}) :
    let Z := KernelScan.solve D A S gen O U (2^(H*costLog n))
      (costLog n) (tableZ n ε) L (j+L^2) s.localRoom law vol base deg
    ∃ i : Instance c (costLog n) (tableZ n ε) L (j+L^2) H Z U T,
      Certified T n L (j+L^2) c ε i.reference ∧
      ∀ data : i.Data, ∀ pol : Instance.Prime Z (costLog n) (tableZ n ε) L (j+L^2) H T,
        Certified T n L (j+L^2) c ε (i.run data pol) := by
  obtain ⟨par,w⟩ := s.budget.inputs _ _ (by positivity) group_cost position_cost
  have cap : Nat.card G ≤ 2^((j+L^2)*costLog n^2) := by
    rw [show (j+L^2)*costLog n^2 = j*costLog n^2 + (L*costLog n)*(L*costLog n) by ring]
    exact size_bound vol (dimension vol) tiny
  obtain ⟨i⟩ := ready s.localRoom law D A S gen vol O U base par distinct sol cap w T deg bs
  exact ⟨i,reference big sm s.budget i size law,certified big sm s.budget i size law⟩

end QIso.PositionScan


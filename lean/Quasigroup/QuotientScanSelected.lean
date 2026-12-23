import Quasigroup.QuotientScanCache
import Quasigroup.QuotientScanCommon

/-! The output lists pick one mathematical witness that proves the quotient equation as well as the subgroup equation. This argument uses no independence of the matrix projections. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
open SmallMove PrimeCuts
variable {G : Type u} [Group G] [Finite G] {c d z L : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable (r : Room c L d z) (law : PrimitiveInput.{u} c)
variable {I : Type u} [Fintype I] (D : I → Input G) (A : ∀ i, Deck (D i).V)
    (S : List G) (gen : groupOf S = ⊤) (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (O : Deck I)
open Isolation
open RootScan
universe v
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] (U : List Y) (m : ℕ)
variable [Finite Y] (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
include r law gen mass base deg


theorem selected :
    let R := (bank D A S gen O d z r law mass).get
    let Z := search D A S O U m R (2^(2*L*d^2/z))
    ∃ E : ∀ i, (D i).Answer (rankCut d z),
      (∀ i, Valid (D i).p (D i).d (rankCut d z) (R i) (E i)) ∧
      let J := Isolation.joint (projections D E)
      Complete J J.index Z ∧ J.index ≤ 2^(2*L*d^2/z) := by
  letI : ∀ i, DecidableEq (D i).V := fun i => (A i).dec
  obtain ⟨E,h⟩ := bank_ok r law D A S gen mass O
  have e : ∀ i, groupOf (RowScan.lists planner D A S gen d z r law mass i) =
      (E i).cut.domain := by
    rw [←bank_list r law D A S gen mass O]
    exact fun i => (h i).group
  have b : (Isolation.joint (projections D E)).index ≤ 2^(2*L*d^2/z) :=
    (Isolation.index _).trans (branches_bound D r.first E mass)
  have a := SmallMove.cross_exact U m S base deg gen
    (RowScan.asks planner r law D A S gen mass O.entries E e O.all) b
  dsimp only
  rw [search_eq r law D A S gen mass O U m]
  exact ⟨E,h,a,b⟩

theorem can_project :
    let R := (bank D A S gen O d z r law mass).get
    let Z := search D A S O U m R (2^(2*L*d^2/z))
    Allowed D (rankCut d z) (groupOf Z.2) := by
  obtain ⟨E,_,v,_⟩ := selected r law D A S gen mass O U m base deg
  exact allowed D E _ v.2.2.1.le

end QIso.QuotientScan


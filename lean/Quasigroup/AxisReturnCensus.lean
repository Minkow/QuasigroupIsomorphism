import Quasigroup.QuotientScanResult
import Quasigroup.RootScanMeter
import Quasigroup.PrimeCutsReadBound

/-! Meter the cached quotient scan without any further position recursion. The selected subgroup supplies its own index bound and all local key lists. -/
set_option autoImplicit false
noncomputable section
namespace QIso.AxisReturn
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
open SmallMove PrimeCuts
variable {G : Type u} [Group G] [Finite G] {c d z L : ℕ}
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 16100
set_option maxHeartbeats 3500000

variable (r : Room c L d z) (law : PrimitiveInput.{u} c)
variable {I : Type u} [Fintype I] (D : I → Input G) (A : ∀ i, Deck (D i).V)
    (S : List G) (gen : groupOf S = ⊤) (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (O : Deck I)
open Isolation
open RootScan
universe v
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] (U : List Y) (m : ℕ)
variable [Finite Y] (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)

include base deg in
theorem census {a : ℕ} (size : Nat.card G ≤ 2^a) :
    RootScan.reads D A S gen O.entries U m d z L r law mass ≤
      readBudget (L*d) a a U.length m S.length (2^(2*L*d^2/z)) := by
  obtain ⟨E,e,h,_,idx,_⟩ := QuotientScan.compiled r law D A S gen mass O U m base deg
  letI : ∀ i, DecidableEq (D i).V := fun i => (A i).dec
  obtain ⟨b,u⟩ := coordinated D A
  have x := PrimeCuts.counted b (RowScan.lists planner D A S gen d z r law mass)
    mass O.all O.once U m S base deg gen size E e (fun i => list_cap D size i _ (h i))
    idx le_rfl
  have y := x.2.2.2.2
  rw [u] at y
  exact y

end QIso.AxisReturn


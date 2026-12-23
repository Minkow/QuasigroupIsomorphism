import Quasigroup.QuotientScanScale

/-! Build a single dependent table of the outputs. Both the search and the quotient construction use this table. -/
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

abbrev Records (D : I → Input G) (l : ℕ) := ∀ i, Output (D i).X (D i).p l

def bank (d z : ℕ) (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (mass : PrimeCuts.volume D ≤ 2^(L*d)) :=
  O.cache (Y := fun i => Output (D i).X (D i).p (rankCut d z)) fun i =>
    record (D i) (A i) S gen d z r law ((PrimeCuts.one D i).trans mass)

def search {l : ℕ} (R : Records D l) (n : ℕ) :=
  letI : ∀ i, DecidableEq (D i).V := fun i => (A i).dec
  fast D O.entries (fun i => (A i).vectors) (fun i => (R i).list) U m S n

include gen r law mass
theorem bank_list :
    (fun i => ((bank D A S gen O d z r law mass).get i).list) =
      RowScan.lists planner D A S gen d z r law mass := by
  rw [bank,Deck.cache_eq]
  exact funext fun i => record_list r law (D i) (A i) S gen _

theorem bank_ok :
    let R := (bank D A S gen O d z r law mass).get
    ∃ E : ∀ i, (D i).Answer (rankCut d z),
      ∀ i, Valid (D i).p (D i).d (rankCut d z) (R i) (E i) := by
  rw [bank,Deck.cache_eq]
  exact Classical.axiomOfChoice fun i =>
    record_exact r law (D i) (A i) S gen ((PrimeCuts.one D i).trans mass)

theorem search_eq :
    search D A S O U m (bank D A S gen O d z r law mass).get (2^(2*L*d^2/z)) =
    RootScan.compute D A S gen O.entries U m d z L r law mass := by
  rw [search,bank_list r law D A S gen mass O]
  rfl

end QIso.QuotientScan


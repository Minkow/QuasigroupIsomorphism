import Quasigroup.RootScanBases

/-! A bound on representative-list reads for the joint search after local key generation. It uses the actual joint index and the logarithmic lengths of the generated local lists. -/
noncomputable section
set_option autoImplicit false
namespace QIso.RootScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
open SmallMove PrimeCuts
variable {G : Type u} [Group G] [Finite G] {c d z L : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable {I : Type u} [Fintype I] (D : I → Input G) (A : ∀ i, Deck (D i).V)
open Isolation
open Separation Carry Wiring ExplicitPosition
open Short Schreier Glue Shifts Wiring.Copies
variable {B H : ℕ} (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (P : Parameters c d z L B)
    (S : List G) (gen : groupOf S = ⊤) (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (order : List I) (all : ∀ i, i ∈ order) (unique : order.Nodup)
universe v
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] (U : List Y) (m : ℕ)
    (T : Board G) (size : Nat.card G ≤ 2^(B*d^2))

def reads (d z L : ℕ) (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (mass : PrimeCuts.volume D ≤ 2^(L*d)) :=
  letI : ∀ i, DecidableEq (D i).V := fun i => (A i).dec
  census D order (fun i => (A i).vectors) (RowScan.lists planner D A S gen d z r law mass)
    U m S (2^(2*L*d^2/z))

variable (E : ∀ i, (D i).Answer (rankCut d z))
    (correct : ∀ i, groupOf (RowScan.lists planner D A S gen d z r law mass i) =
        (E i).cut.domain)
    (small : ∀ i, 2^(RowScan.lists planner D A S gen d z r law mass i).length ≤
      Nat.card (D i).X)
    {W : ℕ} {Q : Finset ℕ}
    (F : Program D E T U (trimList U m S) m (L := L) (A := B) W Q)

include all unique size P correct small
theorem metered :
    let t := (joint (projections D E)).index
    t ≤ 2^(2*L*d^2/z) ∧ compute D A S gen order U m d z L r law mass = F.split.lists ∧
    reads D A S gen order U m d z L r law mass ≤
      readBudget (L*d) (B*d^2) (B*d^2) U.length m S.length t := by
  letI : ∀ i, DecidableEq (D i).V := fun i => (A i).dec
  obtain ⟨b,v⟩ := coordinated D A
  have a := PrimeCuts.metered D P E T U S m order (RowScan.lists planner D A S gen d z r law mass)
    b all correct mass Q F size unique (fun i => list_cap D size i _ (small i))
  dsimp only at a
  rw [v] at a
  exact a

end QIso.RootScan


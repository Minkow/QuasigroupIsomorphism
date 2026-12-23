import Quasigroup.RowScanInputs
import Quasigroup.PrimeCutsProgram

/-! Compute the joint restriction directly by the ambient coset traversal. Its bound uses the product index of the chosen local cuts even in a subdirect image. -/
set_option autoImplicit false
namespace QIso.RowScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
open SmallMove PrimeCuts
variable {G : Type u} [Group G] [Finite G] {c d z L : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable (P : ∀ p : ℕ, ∀ [Fact p.Prime], Planner.{u} p)
    (r : Room c L d z) (law : PrimitiveInput.{u} c)
variable {I : Type u} [Fintype I] (D : I → Input G) (A : ∀ i, Deck (D i).V)
    (S : List G) (gen : groupOf S = ⊤) (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (order : List I)
open Isolation
universe v
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] (U : List Y) (m : ℕ)

def jointKeys (d z L : ℕ) (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (mass : PrimeCuts.volume D ≤ 2^(L*d)) :=
  letI : ∀ i, DecidableEq (D i).V := fun i => (A i).dec
  fast D order (fun i => (A i).vectors) (lists P D A S gen d z r law mass)
    U m S (2^(2*L*d^2/z))

include r law gen mass
theorem joint_exact [Finite Y] (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ m) (all : ∀ i, i ∈ order) :
    let n := 2^(2*L*d^2/z)
    let R := jointKeys P D A S gen order U m d z L r law mass
    ∃ E : ∀ i, (D i).Answer (rankCut d z),
      (∀ i, groupOf (lists P D A S gen d z r law mass i) = (E i).cut.domain) ∧
      Complete (joint (projections D E)) n R ∧ R.1.length ≤ (joint (projections D E)).index := by
  letI : ∀ i, DecidableEq (D i).V := fun i => (A i).dec
  obtain ⟨E,e,_⟩ := available P r law D A S gen mass
  have b : (joint (projections D E)).index ≤ 2^(2*L*d^2/z) :=
    (Isolation.index _).trans (branches_bound D r.first E mass)
  have a := SmallMove.cross_exact U m S base deg gen
    (asks P r law D A S gen mass order E e all) b
  exact ⟨E,e,⟨a.1,a.2.1.trans b,a.2.2⟩,a.2.1⟩

end QIso.RowScan


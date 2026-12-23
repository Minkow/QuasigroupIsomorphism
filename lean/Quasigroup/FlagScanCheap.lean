import Quasigroup.FlagScanFamily

/-! The simultaneous core intersection and its full list of coset representatives use the original generating list and the measured faithful action. In the short-constituent case their index cap is a single power of the volume. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford Tensor.Problem Tensor.Problem.NaturalAction
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000


open PrimeCuts Subgroup
universe v
variable [Finite G] {I : Type u} (D : I → Input G) (A : ∀ i, Deck (D i).V)
    (S : List G) (gen : groupOf S = ⊤) (order : List I)

variable [∀ i, DecidableEq (D i).V]

variable {Y : Type v} [MulAction G Y] [DecidableEq Y] (U : List Y) (m : ℕ)

def allCores (n : ℕ) : List G × List G :=
  fast D order (fun i => (A i).vectors) (localLists D A S gen) U m S n

def Complete (J : Subgroup G) (n : ℕ) (R : List G × List G) : Prop :=
  Gluing.Patch.Covers J R.1 ∧ R.1.length ≤ n ∧
    groupOf R.2 = J ∧ 2^R.2.length ≤ Nat.card G

theorem all_exact [Finite Y] (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
    (all : ∀ i, i ∈ order) {n : ℕ} (bound : (kernel D).index ≤ n) :
    Complete (kernel D) n (allCores D A S gen order U m n) := by
  have r := SmallMove.cross_exact U m S base deg gen (reads D A S gen order all) bound
  exact ⟨r.1,r.2.1.trans bound,r.2.2⟩

theorem narrow_exact [Finite Y] [Fintype I] (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ m) (all : ∀ i, i ∈ order) {l : ℕ}
    (narrow : ∀ i, (flagOf (D i) (A i) S gen).narrow l = true) :
    let n := (PrimeCuts.volume D)^l
    Complete (kernel D) n (allCores D A S gen order U m n) :=
  all_exact D A S gen order U m base deg all (cost D A S gen narrow)
end QIso.FlagScan


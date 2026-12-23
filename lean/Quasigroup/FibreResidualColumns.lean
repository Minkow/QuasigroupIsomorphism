import Quasigroup.FibreResidualSystem
import Mathlib.LinearAlgebra.Basis.Prod

/-! Build coordinates from the given row lists and the single-slot lists. Independent corrections cost one copy of the input width per root. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Glue Glue.Active Gluing Equiv Short Schreier Finset Module
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

open FibreWindow Elimination
variable [Fintype I] [Fintype J] [DecidableEq I] [∀ i, Finite (E i)]
    (L : Rows (ZMod p) E strip) (d : ℕ)

open FibreLinear FlagScan

def columns := width (outputs L) + Nat.card (Index I d)*width (inputs E)

def coords : Unknown L d ≃ₗ[ZMod p] (Fin (columns L d) → ZMod p) := by
  let A := Pi.basis fun j => (outputs L j).basis p
  let B := Pi.basis fun i => (inputs E i).basis p
  let C := A.prod (Pi.basis (fun _ : Index I d => B))
  exact (C.reindex (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_sigma]
    simp [columns,width,Nat.card_eq_fintype_card]))).equivFun

theorem homogeneous (r : Equation (ZMod p) (Unknown L d)) (t : r ∈ system L d) :
    r.Holds 0 := by
  apply (system_iff L d 0).mpr _ r t
  intro i l _
  exact (map_zero l).trans (map_zero _).symm

def lifts := Elimination.generators (coords L d) (system L d)

theorem lifts_count : (lifts L d).length = columns L d :=
  Elimination.count _ _ ⟨0,homogeneous L d⟩

theorem lifts_iff (x : Unknown L d) :
    x ∈ Submodule.span (ZMod p) {y | y ∈ lifts L d} ↔ ∀ r ∈ system L d, r.Holds x :=
  Elimination.kernel _ _ (homogeneous L d) x

end QIso.FibreResidual


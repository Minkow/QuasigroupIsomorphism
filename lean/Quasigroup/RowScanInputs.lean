import Quasigroup.RowScanScale
import Quasigroup.FlagScanCheap

/-! Obtain the projected key lists from the original ambient generators. The existential cuts in the proof are chosen for those lists, not the other way around. -/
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

def lists (d z : ℕ) (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (mass : PrimeCuts.volume D ≤ 2^(L*d)) (i : I) :=
  run P (D i) (A i) S gen d z r law ((PrimeCuts.one D i).trans mass)

include r law gen mass

theorem available : ∃ E : ∀ i, (D i).Answer (rankCut d z),
    (∀ i, groupOf (lists P D A S gen d z r law mass i) = (E i).cut.domain) ∧
    (∀ i, 2^(lists P D A S gen d z r law mass i).length ≤ Nat.card (D i).X) := by
  have h := fun i => run_exact P r law (D i) (A i) S gen ((PrimeCuts.one D i).trans mass)
  choose E e using fun i => (h i).1
  exact ⟨E,e,fun i => (h i).2⟩

variable [∀ i, DecidableEq (D i).V] (E : ∀ i, (D i).Answer (rankCut d z))
    (e : ∀ i, groupOf (lists P D A S gen d z r law mass i) = (E i).cut.domain)
include e in
theorem asks (all : ∀ i, i ∈ order) (g : G) :
    ask D (cached D order (fun i => (A i).vectors) (lists P D A S gen d z r law mass)) g =
      true ↔ g ∈ joint (projections D E) := by
  have part (i : I) : (retain D (fun j => (A j).vectors)
      (lists P D A S gen d z r law mass) i).reader.test ((D i).view g) = true ↔
      (D i).view g ∈ (E i).cut.domain := by
    rw [retain,Sims.memo_ok ((A i).order (D i).p).le ((A i).base (D i).faithful (D i).p),e]
  simp only [ask,cached,List.all_map,List.all_eq_true,Function.comp_apply,part,
    joint,Subgroup.mem_iInf]
  exact ⟨fun h i => h i (all i),fun h i _ => h i⟩

end QIso.RowScan


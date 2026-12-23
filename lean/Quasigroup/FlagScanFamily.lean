import Quasigroup.FlagScanInput
import Quasigroup.PrimeCutsMemo

/-! Prepare a simultaneous membership test for the inverse images of all prime cores, before imposing any dimension cutoff. There is no enumeration of the joint matrix group. -/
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
variable [Finite G] {I : Type u} (D : I → Input G) (A : ∀ i, Deck (D i).V)
    (S : List G) (gen : groupOf S = ⊤) (order : List I)

variable [∀ i, DecidableEq (D i).V]

def localLists (i : I) := keys (D i) (A i) S gen

def file := cached D order (fun i => (A i).vectors) (localLists D A S gen)

theorem one_row (g : G) (i : I) :
    (retain D (fun j => (A j).vectors) (localLists D A S gen) i).reader.test
      ((D i).view g) = true ↔ (D i).view g ∈ core (D i).p (D i).X := by
  have b := (A i).base (D i).faithful (D i).p
  have size := ((A i).order (D i).p).le
  rw [retain,Sims.memo_ok size b,localLists,(keys_exact (D i) (A i) S gen).1]

theorem reads (all : ∀ i, i ∈ order) (g : G) :
    ask D (file D A S gen order) g = true ↔ g ∈ kernel D := by
  simp only [ask,file,cached,List.all_map,List.all_eq_true,Function.comp_apply,
    one_row,kernel,Subgroup.mem_iInf,Subgroup.mem_comap]
  exact ⟨fun h i => h i (all i),fun h i _ => h i⟩

omit [∀ i, DecidableEq (D i).V] in
theorem cost [Fintype I] {l : ℕ}
    (narrow : ∀ i, (flagOf (D i) (A i) S gen).narrow l = true) :
    (kernel D).index ≤ (PrimeCuts.volume D)^l := by
  apply (Subgroup.index_iInf_le _).trans
  unfold PrimeCuts.volume
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod' fun i _ => ?_
  rw [Subgroup.index_comap_of_surjective _ (D i).onto]
  exact (flagOf (D i) (A i) S gen).core_index (D i).faithful (narrow i)
end QIso.FlagScan


import Quasigroup.FlagScanCheap
import Quasigroup.FlagScanCache
import Quasigroup.PrimeCutsParameters

/-! Cache the composition series and use their dimensions to decide the inexpensive branch. A failed test identifies a genuine large constituent. It has no implication about nonisomorphism. -/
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
    (S : List G) (gen : groupOf S = ⊤) (O : Deck I)



variable {Y : Type v} [MulAction G Y] [DecidableEq Y] (U : List Y) (m : ℕ)

variable {d z L l : ℕ}

def attempt (l n : ℕ) : Option (List G × List G) :=
  letI : ∀ i, DecidableEq (D i).V := fun i => (A i).dec
  let T := O.cache (Y := fun i => Equipped (D i).p (D i).X (D i).V)
    (fun i => flagOf (D i) (A i) S gen)
  if O.entries.all (fun i => (T.get i).narrow l) then
    some (fast D O.entries (fun i => (A i).vectors)
      (fun i => (T.get i).kernelKeys (A i) (S.map (D i).view)) U m S n)
  else none

def Fits (l : ℕ) :=
  ∀ i, (flagOf (D i) (A i) S gen).narrow l = true

omit [Finite G] in
theorem rejected {n : ℕ} :
    attempt D A S gen O U m l n = none ↔ ¬ Fits D A S gen l := by
  simp only [attempt,Deck.cache_eq]
  have r : O.entries.all (fun i => (flagOf (D i) (A i) S gen).narrow l) = true ↔
      Fits D A S gen l := by simp only [List.all_eq_true,O.all,true_implies,Fits]
  split
  · rename_i h
    simp [r.mp h]
  · rename_i h
    simp [mt r.mpr h]

omit [Finite G] in
theorem witness {n : ℕ} (h : attempt D A S gen O U m l n = none) :
    ∃ i, ∃ j : (flagOf (D i) (A i) S gen).flag.I,
      l < ((flagOf (D i) (A i) S gen).flag.A j).size := by
  have e := (rejected D A S gen O U m).mp h
  by_contra! bad
  refine e (fun i => List.all_eq_true.mpr fun j _ => decide_eq_true ?_)
  rw [Deck.length _ (D i).p]
  exact bad i j

theorem accepted [Finite Y] [Fintype I] (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ m) {n : ℕ} (enough : (PrimeCuts.volume D)^l ≤ n)
    {R : List G × List G} (h : attempt D A S gen O U m l n = some R) :
    Complete (kernel D) n R := by
  letI : ∀ i, DecidableEq (D i).V := fun i => (A i).dec
  have fits : Fits D A S gen l := by
    by_contra b
    rw [(rejected D A S gen O U m).mpr b] at h
    contradiction
  simp only [attempt,Deck.cache_eq,List.all_eq_true,O.all,true_implies,
    if_pos (show ∀ i, _ from fits),Option.some.injEq] at h
  subst R
  exact all_exact D A S gen O.entries U m base deg O.all ((cost D A S gen fits).trans enough)
end QIso.FlagScan


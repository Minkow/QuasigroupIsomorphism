import Quasigroup.BatchAllGlobal
import Quasigroup.BatchRootComplete
import Quasigroup.FlagScanCache

/-! Cache one list of witnesses for each source name at the chosen base parameter. The old set occurs in all rows. Reading a cached value does not run the comparison again. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchAll
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot
variable [Fintype α] (U : Family.Base V G) (M N : Side α D)
    (i j : V.Names) (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n)
variable (d : Display U) (w : NameBoard.Ready n c ε)
   (top : k ≤ tableZ n ε ^ 6) (left : Cap V M k) (right : Cap V N k)

def deck (V : Family P) : FlagScan.Deck V.Names where
  dec := inferInstance
  entries := Finset.univ.toList
  all _ := by simp
  once := Finset.nodup_toList _

variable (g : G)
abbrev Cell (U : Family.Base V G) (M N : Side α D) (g : G) (n c : ℕ) (ε : ℝ) (i : V.Names) :=
  Output U M N i (U.names.ρ g i) g n c ε

abbrev TableOf (U : Family.Base V G) (M N : Side α D) (g : G) (n c : ℕ) (ε : ℝ) :=
  FlagScan.Deck.Table (Cell U M N g n c ε)

def table : TableOf U M N g n c ε :=
  (deck V).cache (fun i => fixed U M N i (U.names.ρ g i) a m d g w top left)

theorem at_name :
    (table U M N a m d w top left g).get i =
      fixed U M N i (U.names.ρ g i) a m d g w top left := by
  rw [table,FlagScan.Deck.cache_eq]

def sum (B : TableOf U M N g n c ε) := (B.rows.map (fun x => x.snd.spent)).sum

theorem table_cost :
    (sum U M N g (table U M N a m d w top left g):ℝ) ≤ n * fee n (BatchFee.step c) ε := by
  have bound (L : List (Σ i, Cell U M N g n c ε i)) :
      (((L.map fun x => x.snd.spent).sum:ℕ):ℝ) ≤ L.length * fee n (BatchFee.step c) ε := by
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.map_cons,List.sum_cons,Nat.cast_add,List.length_cons,Nat.cast_add,
        Nat.cast_one,add_mul,one_mul,add_comm]
      exact add_le_add ih x.snd.cost
  apply (bound (table U M N a m d w top left g).rows).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold fee; positivity)
  rw [table,FlagScan.Deck.rows_length,FlagScan.Deck.size,← Nat.card_eq_fintype_card]
  exact Nat.cast_le.mpr (names_cap m)

end QIso.BatchAll


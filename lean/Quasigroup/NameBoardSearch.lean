import Quasigroup.NameBoardTests
import Quasigroup.NameBoardLedger

/-! Evaluate each test once. The run obtained by forgetting the ledger is exactly the established record recursion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameBoard
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G X : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 17500
set_option synthInstance.maxHeartbeats 350000
open Records

namespace Tests
variable [Group G] [MulAction G X] [DecidableEq X] (T : Tests G X n c ε)
    (A B : List X) (L : ℕ) (r : G) (S : List G)

def last : Ledger G n c ε :=
  Ledger.leaf r (T.leaf S (positions S L A) (mark A) (fun x => mark B (r • x)))

def search : ℕ → G → List G → Ledger G n c ε
  | 0, u, U => T.last A B L u U
  | k+1, u, U =>
    match pivot U L A with
    | none => T.last A B L u U
    | some x =>
      Ledger.merge (B.map fun y => Ledger.followOne (T.item u U x y) (search k))

def solve (k : ℕ) : Ledger G n c ε :=
  if A.toFinset.card = B.toFinset.card then T.search A B L k r S else Ledger.empty G n c ε

theorem search_run (k : ℕ) :
    (T.search A B L k r S).run = Records.search T.erase A B L k r S := by
  induction k generalizing r S with
  | zero => rfl
  | succ k ih =>
    rw [search,Records.search]
    cases pivot S L A with
    | none => rfl
    | some x =>
      simp only [Ledger.merge,List.map_map,Function.comp_def,Ledger.followOne_run,ih]
      rfl

theorem solve_run (k : ℕ) :
    (T.solve A B L r S k).run = Records.solve T.erase A B L r S k := by
  rw [solve,Records.solve]
  split
  · exact T.search_run A B L r S k
  rfl
end Tests

end QIso.NameBoard


import Quasigroup.PrimarySystem
import Quasigroup.PrimaryProduct

/-! Apply one ordered congruence problem per prime and pull the full product of answers back to the original additive automorphism group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Primary
open Finset Glue
universe u v w
variable {n p m : ℕ} {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable (sq : Squarefree n) (kill : ∀ x : X, n • x = 0)
open Flatten ScalarOrbit
variable (u : X ≃+ Y) (L : List (Condition X Y))
variable [Finite X]

def answers (n : ℕ) (i : Key n) := Doubling.run (tests u L i)

def solve (n : ℕ) : Reply (AddAut X) :=
  if .fail ∈ L then .no else Reply.pull (split n) (Product.collect (answers u L n))

def assigned (n : ℕ) (a : Factors n X) := ∀ i, Doubling.accepts (tests u L i) (a i)

theorem product_ok (n : ℕ) :
    (Product.collect (answers u L n)).Correct (assigned u L n) := by
  intro a
  rw [Product.collected]
  exact forall_congr' fun i => Doubling.correct _ _

include sq kill

theorem correct : (solve u L n).Correct (fun a => Loose (a.trans u) L) := by
  intro a
  dsimp only
  rw [exact sq kill,solve]
  split
  · rename_i m
    exact ⟨fun h => (h.1 m).elim,False.elim⟩
  rename_i k
  rw [and_iff_right k]
  exact Reply.pull_correct _ (faithful sq kill) (product_ok u L n)
    (fun g _ => full sq kill g) a

end QIso.Primary


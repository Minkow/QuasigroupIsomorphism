import Quasigroup.FrameMoveAugment

/-! Turn the restricted product answer into a compressed list for the cyclic orbit tests. The two pullbacks need lifts of representatives and generators only. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot.Move
open Finset Short Glue Schreier Flatten ScalarOrbit
universe u v w
variable {s t r : Shape.{u}} {B C : Block.{u}} {Z : Type v}
open Assembly Palette
variable {m n d T : ℕ} (e₀ : Move s t) (L : Constraints s t)
variable (sq : Squarefree n) (kill : ∀ x : Cell s, n • x = 0)

def listify : Reply (Move s s) → State (Move s s)
  | .no => none
  | .yes g S => some (g,(Set.toFinite S).toFinset.toList)

theorem listified (r : Reply (Move s s)) : reply (listify r) = r := by
  cases r with
  | no => rfl
  | yes g S =>
    have e : {x | x ∈ (Set.toFinite S).toFinset.toList} = S := by ext; simp
    exact congrArg (Reply.yes g) e

def rawAnswer (n : ℕ) := Reply.pull (action s) (Primary.solve e₀.act (augment e₀ L) n)

def coarseAnswer (n : ℕ) (l : Constraints s t) : State (Move s s) :=
  Soluble.shrink (member s) (listify (rawAnswer e₀ l n))

theorem coarse_size {g : Move s s} {S : List (Move s s)}
    (h : coarseAnswer e₀ n L = some (g,S)) : 2^S.length ≤ Nat.card (Move s s) :=
  Soluble.short_reply member_ok _ h

include sq kill

theorem raw_correct : (rawAnswer e₀ L n).Correct (fun g => Loose (e₀.based g).act L) := by
  intro g
  dsimp only
  rw [← represented]
  exact Reply.pull_correct _ (faithful s)
    (Primary.correct sq kill _ _) (contained e₀ L) g

theorem raw_count : (rawAnswer e₀ L n).number ≤ ∑ i : Primary.Key n,
    (Doubling.larger (Primary.tests e₀.act (augment e₀ L) i)).val.number := by
  rw [rawAnswer,Reply.pull_size _ (faithful s) (Primary.correct sq kill _ _) (contained e₀ L)]
  exact Primary.output sq kill _ _

theorem available (U : Suite s t) : Works e₀ U (coarseAnswer e₀ n) := by
  intro l _ g
  rw [coarseAnswer,Soluble.shrink_eq member_ok,listified]
  exact raw_correct e₀ l sq kill g

end QIso.Plot.Move


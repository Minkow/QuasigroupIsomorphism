import Quasigroup.PrimeDerived
import Quasigroup.LiftedColors

/-! A single prime-field procedure supplies the entire reverse pass.
The degree bound, the group order and the numerical base fuel are independent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup Short Shifts Shifts.Board Shifts.Board.Series
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G} 

variable {C : Type u} [Group C] {π : G →* C} {b t d : ℕ} {A : Finset ℕ}
  [Finite G] {X : Type v} {Y : Type w} [Finite X] [Finite Y]
  [MulAction C X] [MulAction G Y] [DecidableEq X] [DecidableEq Y]
  {U : List X} {V : List Y} {m : ℕ}
  (sizeC : Nat.card X ≤ m) (sizeG : Nat.card Y ≤ d)
  (baseC : Sims.Base (⊤ : Subgroup C) U) (baseG : Sims.Base (⊤ : Subgroup G) V)
  {S : List G} (gen : groupOf S = ⊤) (room : Nat.card G < 2^(b+1))
  (cap : Cap A d) (e : Endpoint π b t A)

namespace Endpoint

def schedule : Schedule d A.card (e.chain sizeC sizeG baseC baseG gen room cap) :=
  seriesSchedule cap (Sims.member V d) (Sims.decides sizeG baseG) S gen b room
    (root π U V m d b S) (root_correct sizeC sizeG baseC baseG gen room).1 e.stops
    (base_power baseG sizeG e.primes)

theorem slots_bound :
    slots _ (e.schedule sizeC sizeG baseC baseG gen room cap) ≤ t*(A.card*Nat.log 2 d) :=
  slot_bound _ _

variable (a : Board G) {z M : ℕ} (order : Nat.card G ≤ 2^z)
    (budget : a.weight (A.card*d) ^ (9^t) ≤ M) (pol : Adic.Policy G z d M)

def prepared : (e.route sizeC sizeG baseC baseG gen room cap a).need :=
  supply pol (Sims.decides sizeG baseG) order _
    (e.schedule sizeC sizeG baseC baseG gen room cap) a a.first budget

def byPrimes :
    let r := e.route sizeC sizeG baseC baseG gen room cap a
    ∀ test, ByLists π U V m d b S r.last test → a.Answer :=
  fun test valid => e.usingLists sizeC sizeG baseC baseG gen room _ test valid
    (e.prepared sizeC sizeG baseC baseG gen room cap a order budget pol)

theorem byPrimesCorrect :
    let r := e.route sizeC sizeG baseC baseG gen room cap a
    ∀ test, ∀ good : ByLists π U V m d b S r.last test,
      (Schreier.reply (e.byPrimes sizeC sizeG baseC baseG gen room cap a order budget pol
        test good).val).Correct a.Match :=
  fun test good => (e.byPrimes sizeC sizeG baseC baseG gen room cap a order budget pol test good).property

end Endpoint
end QIso.Separation

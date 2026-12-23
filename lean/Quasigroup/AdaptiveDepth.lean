import Quasigroup.DerivedDepth
import Quasigroup.ResidueSeries

/-! The executing side uses the two original bases. Only the
proof uses an upper bound on the sum of local nilpotency classes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

open Shifts Short
variable {C : Type u} [Group C] {π : G →* C} {b t d : ℕ} {A : Finset ℕ}
  [Finite G] {X : Type v} {Y : Type w} [Finite X] [Finite Y]
  [MulAction C X] [MulAction G Y] [DecidableEq X] [DecidableEq Y]
  {U : List X} {V : List Y} {m : ℕ}
  (sizeC : Nat.card X ≤ m) (sizeG : Nat.card Y ≤ d)
  (baseC : Sims.Base (⊤ : Subgroup C) U) (baseG : Sims.Base (⊤ : Subgroup G) V)
  {S : List G} (gen : groupOf S = ⊤) (room : Nat.card G < 2^(b+1))
  (cap : Cap A d) (e : Endpoint π b t A)

def height (π : G →* C) (U : List X) (V : List Y) (m d b : ℕ) (S : List G) :=
  NormalList.depth (Sims.member V d) S b (root π U V m d b S)

namespace Endpoint
include sizeC sizeG baseC baseG gen room e

theorem actual :
    Endpoint π b (height π U V m d b S) A ∧
      (∀ i, derived (removed π b) i = ⊥ → height π U V m d b S ≤ i) := by
  obtain ⟨last,least⟩ := NormalList.depth_correct (Sims.decides sizeG baseG) room gen
    (root_correct sizeC sizeG baseC baseG gen room).1 e.stops
  exact ⟨⟨e.full,last,e.primes⟩,least⟩

theorem height_bound : height π U V m d b S ≤ t :=
  (e.actual sizeC sizeG baseC baseG gen room).2 _ e.stops

end Endpoint

variable (a : Board G)
abbrev budget (d : ℕ) (V : List Y) := Sims.fuel d V.length

def adapt (f : Endpoint π (budget d V) t A) :
    Board.Route a (removed π (budget d V)) (A.card*d)
      (height π U V m d (budget d V) S) :=
  let z := baseG.room sizeG
  (f.actual sizeC sizeG baseC baseG gen z).1.route sizeC sizeG baseC baseG gen z cap a

end QIso.Separation

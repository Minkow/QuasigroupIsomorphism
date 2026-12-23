import Quasigroup.FibreLinkPlan
import Quasigroup.NameBoardCharge

/-! Return a state and its own charge. The same convention is used for an initial entry, a recursive pivot and a coloring leaf. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeter
open Short Schreier Glue Records FibreLink
universe u
variable {G I J : Type u} [Group G]
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 370000

structure Rate where
  n : ℕ
  c : ℕ
  ε : ℝ

namespace Rate
variable (r : Rate)
abbrev Shot (G : Type u) := NameBoard.Shot G r.n r.c r.ε
abbrev Ledger (G : Type u) := NameBoard.Ledger G r.n r.c r.ε
abbrev Amount := NameBoard.Amount r.n r.c r.ε
def fee := KnownBoard.fee r.n r.c r.ε

def idle (s : State G) : r.Shot G :=
  ⟨s,0,by rw [Nat.cast_zero]; unfold KnownBoard.fee; positivity⟩

def shrink (A : FibreAction.Board G) (q : r.Shot G) : r.Shot G :=
  ⟨reduce A q.state,q.weight,q.paid⟩

end Rate
variable {r : Rate}

abbrev Item (G I J : Type u) (r : Rate) := G → List G → I → J → r.Shot G

def erase (f : Item G I J r) : Matrix.Query G I J := fun g L i j => (f g L i j).state

def shorten (A : FibreAction.Board G) (f : Item G I J r) : Item G I J r :=
  fun g L i j => r.shrink A (f g L i j)

structure Colors (G : Type u) [Group G] (r : Rate) (m : ℕ) where
  ask : ∀ (X : Type u) [MulAction G X] [DecidableEq X],
    List G → List X → (X → Bool) → (X → Bool) → r.Shot G
  ok : ∀ (X : Type u) [MulAction G X] [DecidableEq X] (S : List G) (D : List X),
    Stable S D → D.length ≤ m → ∀ f h, (reply (ask X S D f h).state).Correct (Color S D f h)

def Colors.palette {m : ℕ} (a : Colors G r m) : Palette G m :=
  ⟨fun X _ _ L D f h => (a.ask X L D f h).state,a.ok⟩

end QIso.FibreMeter


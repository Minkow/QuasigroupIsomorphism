import Quasigroup.NormalGateProjection

/-! The lists underlying the tour come from the executable scan. The certificate of maximality and the finite-group theorem used for the index occur solely in the proof. -/
set_option autoImplicit false
namespace QIso.NormalGate
open Short Separation Subgroup
universe u v w
variable {G : Type u} [Group G] {S T U : List G} {b : ℕ}
    {N A : Subgroup G}
set_option maxHeartbeats 950000

variable {C : Type u} [Group C] {X : Type v} {Y : Type w}
  [MulAction C X] [MulAction G Y] [DecidableEq X] [DecidableEq Y]
  (π : G →* C) (U : List X) (V : List Y) (d m : ℕ)

variable [Finite G] [Finite X] [Finite Y] (size : Nat.card X ≤ d) (degree : Nat.card Y ≤ m)
  (front : Sims.Base (⊤ : Subgroup C) U) (back : Sims.Base (⊤ : Subgroup G) V)
  (gen : groupOf S = ⊤) {J : Subgroup G} (h : Restriction π.ker J)

def probe (S : List G) :=
  check (Sims.member V m) S (keys π U V d m S) (Sims.fuel m V.length)

def measured (S : List G) :=
  queries (Sims.member V m) S (keys π U V d m S) (Sims.fuel m V.length)

def compiled : Isolation.Tour J J.index :=
  assemble h (Sims.decides degree back) (back.room degree) gen
    (exact π U V d m size degree front back gen)

include size degree front back gen h

theorem erased :
    (compiled π U V d m size degree front back gen h).lists = scan π U V d m S :=
  lists h (Sims.decides degree back) (back.room degree) gen
    (exact π U V d m size degree front back gen)

theorem recognizes (g : G) : probe π U V d m S g = true ↔ g ∈ J :=
  passes h (Sims.decides degree back) (back.room degree) gen
    (exact π U V d m size degree front back gen) g

theorem requests :
    measured π U V d m S ≤ (J.index+1)*(2*S.length*J.index*J.index) ∧
      (Schreier.raw (probe π U V d m S) S (scan π U V d m S).1).length ≤ 2*S.length*J.index :=
  traffic h (Sims.decides degree back) (back.room degree) gen
    (exact π U V d m size degree front back gen)

end QIso.NormalGate


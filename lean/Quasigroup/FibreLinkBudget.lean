import Quasigroup.FibreLinkRequest

/-! Place the group-order coefficient and the number of record positions in different fields. The coefficient may grow with the input and changes the coloring capacity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
structure Limits where
  group : ℕ
  rows : ℕ
  d : ℕ
  z : ℕ
  pos : 0 < z
  large : 2*(rows+1)*z ≤ d

namespace Limits
variable (l : Limits)
def cut := 100*(l.group+1)*(l.rows+1)*l.z
def slots : ℕ := 2^((l.rows+l.cut)*l.d)
def calls : ℕ := 2^(l.d*l.d/l.z)
def leaves : ℕ := 2^(l.d*l.d/(100*l.z))
def height := l.group*l.d/l.cut
def width : ℕ := 2^(l.cut*l.d)

structure Bounds (G I J : Type u) (l : Limits) : Prop where
  order : Nat.card G ≤ 2^(l.group*l.d*l.d)
  left : Nat.card I ≤ 2^(l.rows*l.d)
  right : Nat.card J ≤ 2^(l.rows*l.d)

end Limits

structure Palette (G : Type u) [Group G] (m : ℕ) where
  ask : ∀ (X : Type u) [MulAction G X] [DecidableEq X],
    List G → List X → (X → Bool) → (X → Bool) → State G
  ok : ∀ (X : Type u) [MulAction G X] [DecidableEq X] (S : List G) (D : List X),
    Stable S D → D.length ≤ m → ∀ f h, (reply (ask X S D f h)).Correct (Color S D f h)

structure Answer {G : Type u} [Group G] (P : G → Prop) (l : Limits) where
  run : Records.Run G
  correct : (reply run.answer).Correct P
  small : run.nodes + run.comparisons ≤ l.calls
  final : run.leaves ≤ l.leaves
end QIso.FibreLink


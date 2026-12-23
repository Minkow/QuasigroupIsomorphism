import Quasigroup.NormalGateVisits
import Quasigroup.NormalGatePrefix
import Quasigroup.NormalGateCompiled

/-! End-to-end bound for list inspections in the kernel restriction. The right side is polynomial in the two degrees, base lengths, input length and actual index. -/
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

def charge (S : List G) :=
  let a := Sims.member (G := G) V m
  let p := price (G := G) V m
  let b := Sims.fuel m V.length
  prelude π U V d m S + selectReads a p (rawKernel π U V d m S) +
    visitReads a p S (keys π U V d m S) b

def allowance (u v d m s r : ℕ) :=
  let b := Sims.fuel m v
  let p := perKey v m b
  perPrelude u v d m s + (u+v)*(d+m)*p + perVisit b s p r

include size degree front back gen h in
theorem budget :
    charge π U V d m S ≤ allowance U.length V.length d m S.length J.index := by
  let a := Sims.member (G := G) V m
  have yes : ∀ g L, a g L = true ↔ g ∈ groupOf L := Sims.decides degree back
  have room := back.room degree
  have cap := price_le (G := G) (b := Sims.fuel m V.length) V m
  have span := exact π U V d m size degree front back gen
  have last := visits yes room cap gen h span (short π U V d m degree back S)
  have mid := (selects yes room cap (rawKernel π U V d m S)).trans
    (Nat.mul_le_mul_right _ (raw_short π U V d m S))
  exact Nat.add_le_add (Nat.add_le_add (prelude_le π U V d m S) mid) last

end QIso.NormalGate


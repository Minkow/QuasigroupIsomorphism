import Quasigroup.NormalGateTour
import Quasigroup.SiftProjection
import Quasigroup.BaseOrder

/-! Extract the hidden kernel from the projected base, thin it once and reuse the same list at every query. All data in the two returned lists are generated from the input. -/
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

def rawKernel (S : List G) :=
  (Sims.lifter π U V (d+m) S).kernel

def keys (S : List G) :=
  select (Sims.member V m) (rawKernel π U V d m S)

def scan (S : List G) :=
  trial (Sims.member V m) S (keys π U V d m S) (Sims.fuel m V.length)

theorem raw_short (S : List G) :
    (rawKernel π U V d m S).length ≤ (U.length+V.length)*(d+m) :=
  Sims.kernel_length π U V _ S

variable [Finite X] [Finite Y] (size : Nat.card X ≤ d) (degree : Nat.card Y ≤ m)
  (front : Sims.Base (⊤ : Subgroup C) U) (back : Sims.Base (⊤ : Subgroup G) V)
  (gen : groupOf S = ⊤)

include size degree front back gen in
theorem exact :
    groupOf (keys π U V d m S) = π.ker := by
  rw [keys,Short.generates (Sims.decides degree back),rawKernel,
    (Sims.lifter_exact π U V (Nat.add_le_add size degree) front back S).kernel,gen,top_inf_eq]

variable [Finite G]
omit [Finite X] in
include degree back in
theorem short (S : List G) :
    (keys π U V d m S).length ≤ Sims.fuel m V.length :=
  Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (((Short.short (Sims.decides degree back) _).trans (NormalList.in_G _)).trans_lt
      (back.room degree)))

end QIso.NormalGate


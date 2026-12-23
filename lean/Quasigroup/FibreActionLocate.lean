import Quasigroup.FibreActionOrbit
import Quasigroup.OrbitActual

/-! Decide equality of quotient labels by an orbit search on the old labels. The search uses generators of the removed subgroup and may start at any representative. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable (B : Board H) (N : Subgroup H)
open Short
variable (L : List H) (p : groupOf L = N)
def hit (x y : B.X) : Bool :=
  letI := B.labels.present
  letI := B.labels.dec
  letI := B.action
  (Position.locate L x y).isSome

include p in
theorem hit_iff (x y : B.X) : hit B L x y = true ↔ name B N x = name B N y := by
  letI := B.labels.present
  letI := B.labels.dec
  letI := B.action
  rw [hit,Option.isSome_iff_ne_none,Ne,Position.missed,not_not,p,eq]
  rfl

def same (x y : Classes B N) : Bool :=
  Quotient.liftOn₂ x y (hit B L) (by
    intro a b c d e f
    have a' : name B N a = name B N c := Quotient.sound e
    have b' : name B N b = name B N d := Quotient.sound f
    apply Bool.eq_iff_iff.mpr
    rw [hit_iff B N L p,hit_iff B N L p,a',b'])

theorem same_iff (x y : Classes B N) : same B N L p x y = true ↔ x = y := by
  obtain ⟨a,rfl⟩ := onto B N x
  obtain ⟨b,rfl⟩ := onto B N y
  exact hit_iff B N L p a b

def orbits : FlagScan.Deck (Classes B N) :=
  letI : DecidableEq (Classes B N) := fun x y => decidable_of_iff _ (same_iff B N L p x y)
  push B.labels (name B N) (onto B N)
end QIso.FibreAction


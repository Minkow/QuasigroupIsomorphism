import Quasigroup.SiftProjection

/-! An explicit permutation representation of a quotient, allowed to land in a larger ambient group. Only the image is needed for sifting. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Short Subgroup
universe u v w
variable {G H : Type u} [Group G] [Group H]
set_option maxHeartbeats 470000

structure Data (G : Type u) [Group G] where
  C : Type u
  [group : Group C]
  view : G →* C
  X : Type u
  [move : MulAction C X]
  [fin : Finite X]
  dec : DecidableEq X
  points : List X
  base : Sims.Base (⊤ : Subgroup C) points

attribute [instance] Data.group Data.move Data.fin

namespace Data
variable (A : Data G)

def before (f : H →* G) : Data H where
  C := A.C
  view := A.view.comp f
  X := A.X
  dec := A.dec
  points := A.points
  base := A.base

theorem preimage (f : H →* G) : (A.before f).view.ker = A.view.ker.comap f := rfl

def empty (G : Type u) [Group G] : Data G where
  C := (⊥ : Subgroup G)
  view := 1
  X := ULift.{u} (Fin 0)
  move := {smul := fun _ x => x,one_smul := fun _ => rfl,mul_smul := fun _ _ _ => rfl}
  dec := inferInstance
  points := []
  base := fun _ _ _ => Subsingleton.elim _ _

theorem void : (empty G).view.ker = ⊤ := by
  ext x
  exact iff_of_true (MonoidHom.mem_ker.mpr rfl) (mem_top _)

theorem no_points : Nat.card (empty G).X = 0 := by
  change Nat.card (ULift.{u} (Fin 0)) = 0
  simp
end Data

end QIso.QuotientScan


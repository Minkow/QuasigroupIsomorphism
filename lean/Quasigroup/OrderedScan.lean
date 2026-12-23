import Quasigroup.RotationScan

/-! Explicit lexicographic comparison from two lists. First list
the cyclic positions. Compare vectors by listing every color in a
common order for the two inputs. -/
set_option autoImplicit false
namespace QIso.Shifts.Code
universe u v

def listOrder {X : Type u} {Y : Type v} [LinearOrder Y] (L : List X) (all : ∀ x, x ∈ L) :
    LinearOrder (X → Y) :=
  LinearOrder.lift' (fun v => L.map v) (fun _ _ e =>
    funext (fun x => List.map_inj_left.mp e x (all x)))

variable {R : Type u} [AddCommGroup R] [DecidableEq R] [Fintype R]
    {Z : Type v} (U : List R) (full : ∀ a, a ∈ U)

def ordered [LinearOrder Z] : Code R Z :=
  letI : LinearOrder (R → Z) := listOrder U full
  scan least U full

def vector (L : List Z) (all : ∀ z, z ∈ L) : Code R (Z → ℤ) :=
  letI : LinearOrder (Z → ℤ) := listOrder L all
  ordered U full

end QIso.Shifts.Code

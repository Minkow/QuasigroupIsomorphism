import Quasigroup.CyclicFieldPrimary
import Quasigroup.CyclicFieldScan
import Quasigroup.CyclicFieldCount

/-! Output with the chosen submodule, its action, the inclusion in the original representation, scalar graphs and numeric rank. No field representation is required as input. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (gen : groupOf S = ⊤)
open FlagScan
set_option maxHeartbeats 680000

structure Data (G : Type u) (X : Type v) [Group G] [AddCommGroup X] [DistribMulAction G X] where
  V : Type v
  [add : AddCommGroup V]
  [action : DistribMulAction G V]
  table : Deck V
  inc : V →+ X
  injective : Function.Injective inc
  moves : ∀ (g : G) z, inc (g • z) = g • inc z
  unit : V
  rows : List (Row V)

attribute [instance] Data.add Data.action

namespace Data
variable (D : Data G X)

def q := D.rows.length
def rank := Nat.log D.q D.table.entries.length
def degree (p : ℕ) := Nat.log p D.q
def keys := D.rows.map Row.key

def mul (c z : D.V) : D.V :=
  letI := D.table.dec
  value D.rows c z

def inverse (c : D.V) : D.V :=
  letI := D.table.dec
  (D.keys.find? fun t => decide (D.mul c t = D.unit)).getD 0

end Data

variable (A : Deck X)

def atPoint [DecidableEq X] [Fintype X] (x : X) : Data G X :=
  let C := listOf S A x
  letI := move S gen x
  letI := C.present
  letI := C.dec
  { V := primary S x
    table := C
    inc := (primary S x).subtype
    injective := Subtype.val_injective
    moves := fun _ _ => rfl
    unit := point S x
    rows := scan S (point S x) C.entries }

def compute : Data G X :=
  letI := A.dec
  letI := A.present
  atPoint S gen A (first S A.entries)
end QIso.CyclicField


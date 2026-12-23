import Quasigroup.FibreMeterRates

/-! Locate the original indices for each comparison and keep the charge of that specific comparison. Erasing amounts gives exactly the unweighted search. -/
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
variable [Finite I] [Finite J] {r : Rate} {l : Limits}
    {R : FibreLink.Matrix G I J} (T : Item G I J r) (S : List G)

variable (colors : Colors G r l.slots) (a : R.Anchors) [DecidableEq a.relation.Class]

def pivot (g : G) (L : List G) (x y : a.relation.Class) : r.Shot G :=
  match a.source x, a.target y with
  | some i, some j => T g L i j
  | _, _ => NameBoard.zero _ _ _ _

def tests : NameBoard.Tests G a.relation.Class r.n r.c r.ε :=
  ⟨pivot T a,colors.ask _⟩

theorem erase_tests : (tests T colors a).erase =
    ⟨a.entry (erase T),colors.palette.ask _⟩ := by
  have e : (fun g L x y => (pivot T a g L x y).state) = a.entry (erase T) := by
    funext g L x y
    unfold pivot Matrix.Anchors.entry
    cases a.source x <;> cases a.target y <;> rfl
  unfold tests NameBoard.Tests.erase
  rw [e]
  rfl

def play : r.Ledger G := (tests T colors a).solve (a.relation.names (Matrix.left I J))
    (a.relation.names (Matrix.right I J)) l.width 1 S l.height

theorem plays [Finite G] (h : R.Sound (erase T)) (cap : l.Bounds G I J) :
    (play T S colors a).run = (Matrix.walk (erase T) h cap colors.palette 1 S a).run := by
  rw [play,NameBoard.Tests.solve_run,erase_tests]
  rfl

end QIso.FibreMeter


import Quasigroup.PositionTour
import Quasigroup.LiftGroup
import Quasigroup.Sifting

/-! Store a row of source representatives for each point of a target list. The source action need not be faithful. Shorten generators before starting each subsequent row. -/
set_option autoImplicit false
namespace QIso.Sims.Target
open Short
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X] [Fintype X]
  {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

structure Rows (G X : Type*) where
  rows : List (X × List G)
  kernel : List G

def build (member : G → List G → Bool) : List X → List G → Rows G X
  | [], S => ⟨[],S⟩
  | x::U, S =>
    let T := select member (Position.generators S x)
    let D := build member U T
    ⟨(x,Position.reps S x)::D.rows,D.kernel⟩

def prepare (member : G → List G → Bool) (U : List X) (S : List G) :=
  build member U (select member S)

def follow : List (X × List G) → (X → X) → G
  | [], _ => 1
  | (x,V)::L, q =>
    let a := (V.find? (fun t => decide (t • x = q x))).getD 1
    a * follow L (fun y => a⁻¹ • q y)

include ok

theorem fiber (U : List X) (S : List G) (g : G) :
    g ∈ groupOf (build member U S).kernel ↔ g ∈ groupOf S ∧ ∀ x ∈ U, g • x = x := by
  induction U generalizing S with
  | nil => simp [build]
  | cons x U ih =>
    rw [build]
    dsimp only
    rw [ih,Short.generates ok,Position.stab,Subgroup.mem_inf]
    simp only [List.forall_mem_cons,and_assoc]
    rfl

theorem kernel (U : List X) (S : List G) (g : G) :
    g ∈ groupOf (prepare member U S).kernel ↔ g ∈ groupOf S ∧ ∀ x ∈ U, g • x = x := by
  rw [prepare,fiber ok,Short.generates ok]

end QIso.Sims.Target

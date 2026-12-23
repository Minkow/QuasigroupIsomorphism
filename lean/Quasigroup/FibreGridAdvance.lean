import Quasigroup.FibreGridEngine

/-! Advance from a stored page to the next page. The projected state of each cell is thinned before storage, independent of how many intermediate witnesses survived. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreGrid
open Short Schreier Glue Equiv Consistency Records Sweep FibreLink FibreMeter
universe u
variable {G I X : Type u} [Group G] {b : ℝ}
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 370000

open FibreNode FibreMeet Glue.Active
variable {H J : Type u} [Group H] {T : I → Type u} [∀ i, Group (T i)]
    {π : H →* G} {D : Extension T π} {B : Extension.Tests π J}
    [Fintype I] [∀ i, IsSimpleGroup (T i)] {na : ∀ i, Diagonal.Nonabelian (T i)}
    [Finite X] {M : Route D na X} {s : ℕ}
open FibreAction
variable {l : Limits} {r : Rate} [Finite G]
namespace Engine
variable (E : Engine π.range I X l r b)
    (L : Data π.range I X) (h : Valid B M s L)

def build (h : Valid B M s L) : Build π.range I X (price l r) :=
  fun i j x y =>
    let t := (E.task L h i j x y).solve E.A E.based E.S E.full
    ⟨reduce E.A t.state,t.spent,t.paid⟩

theorem valid (h : Valid B M s L) : Good B M (s+1) (E.build L h) := by
  intro i j x y g
  let t := (E.task L h i j x y).solve E.A E.based E.S E.full
  exact (M.next B).symm.trans ((t.correct g).trans
    (Soluble.shrink_eq (member_iff E.A E.based) t.state g).symm)

def advance (h : Valid B M s L) : Page B M (s+1) (count I X * price l r) :=
  materialize (E.build L h) (E.valid L h)

def finish (h : Valid B M s L) :
    Evaluation (fun g : π.range => (Route.last D na B s).covers g.val) l r :=
  (E.last L M h).solve E.A E.based E.S E.full
end Engine

end QIso.FibreGrid


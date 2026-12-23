import Quasigroup.FibreGridPage

/-! The last matrix uses the old diagonal entries. Merge by the image of the position and intersect the result with the incoming coset once. -/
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
variable (q : Solver π.range b) (L : Data π.range I X)
    (i j : I) (x y : X) (k l : I)

def finalCell (M : Route D na X) :=
  collect M.owner j (fun x => read L i i x x)

def diagonal (M : Route D na X) (g : π.range) (S : List π.range) :=
  q.run (some (g,S)) (finalCell L i j M)

variable (h : Valid B M s L)
include h
theorem joined : (reply (finalCell L i j M)).Correct
    (fun g => (Route.last D na B s).edge i j g.val) := by
  let R := Route.last D na B s
  let P := fun x (g : π.range) => M.Cell B s i i x x g.val
  have cl : Closed {g | ∃ x, M.owner x = j ∧ P x g} := by
    intro a u b v c w
    exact (M.diagonal B).mp (R.merge ((M.diagonal B).mpr w) ((M.diagonal B).mpr v)
      ((M.diagonal B).mpr u))
  intro g
  exact (M.diagonal B).trans (collect_ok M.owner j (fun x => read L i i x x)
    (P := P) (fun x => h i i x x) cl g)

theorem diagonal_ok (g : π.range) (S : List π.range) :
    (reply (diagonal q L i j M g S).state).Correct
      (fun a => a ∈ coset g (groupOf S) ∧ (Route.last D na B s).edge i j a.val) :=
  fun a => (and_congr Iff.rfl (joined L i j h a)).trans
    (q.ok (some (g,S)) (finalCell L i j M) a)

end QIso.FibreGrid


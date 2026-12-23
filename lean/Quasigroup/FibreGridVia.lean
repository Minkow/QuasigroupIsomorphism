import Quasigroup.FibreGridPage

/-! A middle comparison reads two old cells with the same mark and intersects them. Only then are the results for a fixed target position merged. The queried coset is imposed last. -/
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

def halves (z : X) := q.run (read L i k x z) (read L k j z y)
def via (M : Route D na X) := batch M.owner l (halves q L i j x y k)

variable (h : Valid B M s L)
include h
theorem via_ok : (reply (via q L i j x y k l M).state).Correct
    (fun g => M.Via B s i j x y k l g.val) := by
  rw [via,batch_eq]
  let P := fun z (g : π.range) => M.Cell B s i k x z g.val ∧ M.Cell B s k j z y g.val
  have each (z : X) : (reply (halves q L i j x y k z).state).Correct (P z) := by
    intro g
    exact (and_congr (h i k x z g) (h k j z y g)).trans (q.ok _ _ g)
  apply collect_ok M.owner l _ each
  intro a u b v c w
  exact M.via_merge B w v u

omit h in
def run (M : Route D na X) (g : π.range) (S : List π.range) :=
  two q (via q L i j x y k l M) (read L i j x y) (some (g,S))

theorem run_ok (g : π.range) (S : List π.range) :
    (reply (run q L i j x y k l M g S).state).Correct
      (fun a => a ∈ coset g (groupOf S) ∧ (M.matrix B s i j x y).edge k l a.val) := by
  intro a
  let t := via q L i j x y k l M
  let u := q.run (read L i j x y) t.state
  have uok : (M.matrix B s i j x y).edge k l a.val ↔ Has u.state a :=
    (and_congr (h i j x y a) (via_ok q L i j x y k l h a)).trans (q.ok _ _ a)
  exact (and_congr Iff.rfl uok).trans (q.ok (some (g,S)) u.state a)

end QIso.FibreGrid


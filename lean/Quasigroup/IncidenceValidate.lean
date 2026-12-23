import Quasigroup.IncidenceTable
import Quasigroup.SyntheticGreedy

/-! The list implementation builds an affine patch by a single pass through the input. No search over subsets is involved. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Incidence
open Synthetic Finset
variable {P : Space} {a b c x y z : P.X} {h : Horizon P}
  {i j k o i' j' k' : Pt h} {p q : Dir h}
  {E : Data P.X} {T : Board P.X}

structure Correct (P : Space) (E : Data P.X) : Prop where
  all : ∀ x, x ∈ E.points
  test : ∀ x y z, E.line x y z = true ↔ On x y z

structure Ready (h : Horizon P) (T : Board P.X) : Prop where
  aff : ∀ x, x ∈ T.affine ↔ x ∉ h.H
  inf : ∀ x, x ∈ T.ideal ↔ x ∈ h.H
  test : ∀ x y z, T.line x y z = true ↔ On x y z

namespace Correct
variable (g : Correct P E)

include g

theorem join (S : List P.X) (x : P.X) :
    (E.join S x).toFinset = cone x S.toFinset := by
  ext z
  simp [Data.join,cone_iff,g.all,g.test]

theorem update (S : List P.X) (x : P.X) :
    (E.update S x).toFinset = trial x S.toFinset := by
  have iff : (E.points.all (fun y => (E.join S x).contains y)) = true ↔
      cone x S.toFinset = univ := by
    rw [← g.join,eq_univ_iff_forall]
    simp [g.all]
  unfold Data.update trial
  simp only [iff]
  split
  · rfl
  exact g.join _ _

theorem fold (L S : List P.X) :
    (L.foldl E.update S).toFinset = scan S.toFinset L := by
  induction L generalizing S with
  | nil => rfl
  | cons x L ih => rw [List.foldl_cons,ih,g.update,scan]

theorem make (x : P.X) : ∃ h : Horizon P, Ready h (E.make x) := by
  let D := E.points.foldl E.update [x]
  have y : D.toFinset = scan {x} E.points := by simpa using g.fold E.points [x]
  have s := scan_law (proper_single x) E.points
  have r : Proper D.toFinset := y.symm ▸ s.1
  have m (z) (a : z ∉ D.toFinset) (w) : ∃ t ∈ D.toFinset, On z t w := by
    apply cone_iff.mp
    rw [y,s.2.2 z (g.all z) (y ▸ a)]
    exact mem_univ _
  refine ⟨⟨D.toFinset,r,m⟩,?_,?_,g.test⟩
  · intro i
    simp [Data.make,D,g.all]
  intro i
  exact List.mem_toFinset.symm

theorem start : ∃ T, E.start = some T ∧ ∃ h : Horizon P, Ready h T := by
  obtain ⟨x,_⟩ := avoid (P := P) (S := ∅) (by simp)
  have u := g.all x
  unfold Data.start
  cases e : E.points with
  | nil => simp [e] at u
  | cons i L => exact ⟨E.make i,rfl,g.make i⟩

end Correct

end QIso.Geometry.Incidence


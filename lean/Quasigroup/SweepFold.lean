import Quasigroup.SweepPrefix

/-! Visit an ordered list of root names from right to left. Each branch list is joined before the next name is used. Prefix tables are shared by every surviving branch. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}
open Agenda
variable {I : Type v}
namespace Names
variable (o : Sheet H K) (a : Ink α) (src : I → H.Orbits) (dst : I → K.Orbits)
  (labels : ∀ i x y, a.fit x y → H.index x = src i → K.index y = dst i)

def walk (l : List I) : Sheet (portion H src l) (portion K dst l) :=
  match l with
  | [] => Problem.unchanged o _ a (nil H src).symm
  | i::l => Problem.single (walk l) (point H src i)
      (inserting H src l i (point_in H src i)) _ a

theorem before (l : List I) (u : f ∈ (walk o a src dst l).data.read.accepts) :
    f ∈ o.data.read.accepts := by
  induction l with
  | nil => rw [walk,Problem.unchanged_iff] at u; exact u.1
  | cons i l ih => rw [walk,Problem.single_iff] at u; exact ih u.1

include labels in
theorem after (l : List I) (v : (portion H src l).S ⊆ H'.S)
    (u : f ∈ o.data.read.accepts) (r : Rows H' K' a f) :
    f ∈ (walk o a src dst l).data.read.accepts := by
  have row (k : List I) (inside : (portion H src k).S ⊆ H'.S) :=
    restrict src dst r (o.check f u).range
      (fun i h => labels i _ _ (r.labels _ h) (point_in H src i)) k inside
  induction l with
  | nil =>
    rw [walk,Problem.unchanged_iff]
    exact ⟨u,row [] v⟩
  | cons i l ih =>
    rw [walk,Problem.single_iff]
    exact ⟨ih ((mono H src (List.subset_cons_of_subset _ (List.Subset.refl _))).trans v),
      row _ v⟩

variable (l : List I) (span : (portion H src l).S = H'.S) (K' : Stage Q)

def finish := Problem.unchanged (walk o a src dst l) K' a span

include labels in
theorem finish_iff (f : Perm α) :
    f ∈ (finish o a src dst l span K').data.read.accepts ↔
      f ∈ o.data.read.accepts ∧ Rows H' K' a f := by
  rw [finish,Problem.unchanged_iff]
  exact ⟨fun h => ⟨before o a src dst l h.1,h.2⟩,
    fun h => ⟨after o a src dst labels l (le_of_eq span) h.1 h.2,h.2⟩⟩

end Names

end QIso.Sweep


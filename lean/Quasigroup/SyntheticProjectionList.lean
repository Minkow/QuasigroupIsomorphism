import Quasigroup.SyntheticAction

/-! A single image in a central motion can be found by a finite incidence predicate with no quantification over permutations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}

theorem Good.unique (a : Ray c i i') (b : Good c i i' j j') (y : Good c i i' j l) :
    j' = l := by
  by_cases e : On i.val c j.val
  · obtain ⟨k,n⟩ := off_line i c
    obtain ⟨k',d,f⟩ := a.project n
    have u := swap_base e n b.ray.left
    exact (u.reverse d.left).unique b.ray y.ray
      (b.comp n d f u.ne) (y.comp n d f u.ne) d
  exact (Separate.reverse e a.left).unique b.ray y.ray (b.off e) (y.off e) a

theorem Extends.unique (a : Ray c i i') (b : Extends c i i' j j')
    (d : Extends c i i' j l) : j' = l := by
  rcases b with ⟨z,rfl⟩|b <;> rcases d with ⟨y,rfl⟩|d
  · rfl
  · exact (d.ray.left z).elim
  · exact (b.ray.left y).elim
  exact b.unique a d

def candidates (c : P.X) (i i' j : Pt h) :=
  univ.filter fun j' : Pt h => Extends c i i' j j'

theorem singleton (a : Ray c i i') (j : Pt h) : (candidates c i i' j).card = 1 := by
  obtain ⟨l,e,_⟩ := prolong a j
  apply card_eq_one.mpr
  refine ⟨l,?_⟩
  ext k
  rw [candidates,mem_filter,mem_singleton]
  exact ⟨fun t => Extends.unique a t.2 e,fun t => ⟨mem_univ _,t.symm ▸ e⟩⟩

theorem projects_iff (a : Ray c i i') (F : Equiv.Perm (Pt h)) :
    (∀ j, F j ∈ candidates c i i' j) ↔
      Dilates F ∧ F i = i' ∧ ∀ j, (j.val = c ∧ F j = j) ∨ Ray c j (F j) := by
  constructor
  · intro t
    have k (j : Pt h) := (mem_filter.mp (t j)).2
    exact ⟨fun j l => Extends.parallel a (k j) (k l),
      Extends.unique a (k i) (Or.inr (Good.initial a)),fun j => (k j).imp_right Good.ray⟩
  rintro ⟨f,r,v⟩ j
  refine mem_filter.mpr ⟨mem_univ _,(v j).imp_right (fun e => ?_)⟩
  refine ⟨e,fun n => by rw [← r]; exact f n.ne,?_⟩
  intro k k' m t w z
  have g : Par i k i' (F k) := by rw [← r]; exact f m.ne
  have b := (m.reverse a.left).unique t
    ((v k).resolve_left fun y => m.out y.1) w g a
  rw [b]
  exact f z

end QIso.Geometry.Synthetic


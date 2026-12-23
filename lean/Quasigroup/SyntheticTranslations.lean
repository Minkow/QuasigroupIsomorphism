import Quasigroup.SyntheticParallel

/-! The translations act freely. Closure under products of different directions follows from the geometry of a fixed-point-free dilatation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}
variable {F G J : Equiv.Perm (Pt h)}

theorem Along.fix_off (a : Along p F) (d : Dilates F) (e : F i = i)
    (s : Separate p.val i j) : F j = j := by
  have n : ¬On j.val p.val i.val := s.reverse (distinguished i p)
  exact Subtype.ext (unique_meet n (a j) on_left (d.fixed_line e j) on_right)

theorem Along.fix (a : Along p F) (d : Dilates F) (e : F i = i) : F = 1 := by
  apply Equiv.ext
  intro j
  by_cases s : On i.val p.val j.val
  · obtain ⟨k,n⟩ := off_line i p.val
    exact a.fix_off d (a.fix_off d e n) (swap_base s n (distinguished j p))
  exact a.fix_off d e s

theorem Along.product_free (n : p ≠ q) (a : Along p F) (b : Along q G)
    (d : Dilates F) (e : F ≠ 1) (i : Pt h) : i ≠ (F * G) i := by
  intro y
  have w : G i ≠ i := by
    intro t
    apply e
    apply a.fix d (i := i)
    exact (congrArg F t).symm.trans y.symm
  have z : At (G i) i p := by
    have u : F (G i) = i := y.symm
    have r := a.at_of (i := G i) (fun v => w (v.trans u))
    rwa [u] at r
  exact n (z.unique (b.at_of w.symm).swap)

theorem has_direction (d : Dilates F) (e : ∀ i, i ≠ F i) : ∃ p, Along p F := by
  obtain ⟨x,y⟩ := h.proper.2.2
  let i : Pt h := ⟨x,y⟩
  obtain ⟨p,t⟩ := end_of (e i)
  exact ⟨p,fun j => ((d.direction e i j).send t).line⟩

def translations (h : Horizon P) : Subgroup (Equiv.Perm (Pt h)) where
  carrier := {F | Dilates F ∧ ∃ p, Along p F}
  one_mem' := by
    obtain ⟨x,y⟩ := h.proper.1
    exact ⟨Dilates.one h,⟨x,y⟩,fun _ => on_left⟩
  mul_mem' := by
    rintro F G ⟨d,p,a⟩ ⟨u,q,b⟩
    refine ⟨d.mul u,?_⟩
    by_cases t : p = q
    · subst q
      exact ⟨p,a.mul b⟩
    by_cases e : F = 1
    · rw [e,one_mul]
      exact ⟨q,b⟩
    exact has_direction (d.mul u) (Along.product_free t a b d e)
  inv_mem' := by
    rintro F ⟨d,p,a⟩
    exact ⟨d.inv,p,a.inv⟩

theorem reaches (u : At i j p) :
    ∃ T : translations h, T.val i = j ∧ Along p T.val := by
  obtain ⟨F,d,e,t⟩ := projective_motion (ray_of_at p u)
  have y : Along p F := fun k => ((t k).resolve_left (fun f => distinguished k p f.1)).on
  exact ⟨⟨F,d,p,y⟩,e,y⟩

end QIso.Geometry.Synthetic


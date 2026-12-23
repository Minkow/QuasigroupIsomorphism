import Quasigroup.IncidenceOff

/-! The executable projection needs at most two off-line projections and one auxiliary point. Any auxiliary point gives the prescribed image. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Incidence
open Synthetic Finset
variable {P : Space} {a b c x y z : P.X} {h : Horizon P}
  {i j k o i' j' k' : Pt h} {p q : Dir h}
  {E : Data P.X} {T : Board P.X}

variable {F : Equiv.Perm (Pt h)}

namespace Ready
variable (g : Ready h T)
include g

theorem central (a : Ray c i i') (w : j' ∈ candidates c i i' j) :
    T.central c i.val i'.val j.val = some j'.val := by
  unfold Board.central
  rcases (mem_filter.mp w).2 with ⟨z,rfl⟩|b
  · rw [if_pos z]
    rfl
  rw [if_neg b.ray.left]
  by_cases e : On i.val c j.val
  · have y := (g.test _ _ _).mpr e
    obtain ⟨k,n,s⟩ := g.auxiliary i c
    obtain ⟨k',t,u⟩ := a.project n
    have v := swap_base e n b.ray.left
    have z := g.off a t n u
    have z' := g.off t b.ray v (b.comp n t u v.ne)
    simp [y,s,z,z']
  have y : T.line i.val c j.val = false := by
    have u := mt (g.test _ _ _).mp e
    simpa using u
  simp [y,g.off a b.ray e (b.off e)]

theorem field (u : At o i p) :
    x ∈ T.field o.val i.val ↔ ∃ j : Pt h, j.val = x ∧ On o.val p.val j.val := by
  rw [Board.field,List.mem_filter,g.aff,g.test]
  constructor
  · exact fun v => ⟨⟨x,v.1⟩,rfl,v.2.sub on_left u.line⟩
  rintro ⟨j,rfl,w⟩
  exact ⟨j.property,w.sub on_left u⟩

theorem axis (o : Pt h) (p : Dir h) :
    ∃ i : Pt h, T.axis o.val p.val = some i.val ∧ At o i p := by
  obtain ⟨j,n,e⟩ := third_pt o p
  have v : (j.val != o.val && T.line o.val p.val j.val) = true := by
    simp [apart_pts n.symm,g.test,e]
  obtain ⟨x,w⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    (show ∃ y ∈ T.affine, (y != o.val && T.line o.val p.val y) = true from
      ⟨_,g.aff_mem j,v⟩))
  let i : Pt h := ⟨x,(g.aff _).mp (List.mem_of_find?_eq_some w)⟩
  have t : i.val ≠ o.val ∧ On o.val p.val i.val := by
    simpa [i,g.test] using List.find?_some w
  exact ⟨i,w,dir_at t.2 (fun d => t.1 (congrArg Subtype.val d.symm))⟩

end Ready

end QIso.Geometry.Incidence


import Quasigroup.IncidenceValidate
import Quasigroup.SyntheticProjectionList

/-! A radial projection off the base line is determined by one direction lookup and a two-line intersection. -/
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

theorem aff_mem (i : Pt h) : i.val ∈ T.affine := (g.aff _).mpr i.property
theorem inf_mem (p : Dir h) : p.val ∈ T.ideal := (g.inf _).mpr p.property

theorem dir (t : At i j p) : T.dir i.val j.val = some p.val := by
  obtain ⟨x,e⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    (show ∃ x ∈ T.ideal, T.line i.val j.val x = true from
      ⟨_,g.inf_mem p,(g.test _ _ _).mpr t⟩))
  let q : Dir h := ⟨x,(g.inf x).mp (List.mem_of_find?_eq_some e)⟩
  have u : At i j q := (g.test _ _ _).mp (List.find?_some e)
  rw [t.unique u]
  exact e

theorem intersection (n : Separate c j i') (a : Ray c j j')
    (b : At i' j' p) :
    T.affine.find? (fun z => T.line j.val c z && T.line i'.val p.val z) = some j'.val := by
  let test := fun z => T.line j.val c z && T.line i'.val p.val z
  have w : test j'.val = true := Bool.and_eq_true_iff.mpr
    ⟨(g.test _ _ _).mpr a.on,(g.test _ _ _).mpr b.line⟩
  obtain ⟨x,e⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    (show ∃ z ∈ T.affine, test z = true from ⟨_,g.aff_mem j',w⟩))
  have y := Bool.and_eq_true_iff.mp (show test x = true from List.find?_some e)
  have m := unique_meet n ((g.test _ _ _).mp y.1) a.on ((g.test _ _ _).mp y.2) b.line
  exact e.trans (congrArg some m)

theorem off (a : Ray c i i') (b : Ray c j j') (n : Separate c i j)
    (w : Par i j i' j') : T.off c i.val i'.val j.val = some j'.val := by
  obtain ⟨p,t,r⟩ := w
  unfold Board.off
  rw [g.dir t]
  exact g.intersection ((n.reverse a.left).second a) b r

theorem auxiliary (i : Pt h) (c : P.X) : ∃ k : Pt h, Separate c i k ∧
    T.affine.find? (fun y => !T.line i.val c y) = some k.val := by
  obtain ⟨l,w⟩ := off_line i c
  have d : (!T.line i.val c l.val) = true := by
    have u := mt (g.test _ _ _).mp w
    cases v : T.line i.val c l.val with
    | false => rfl
    | true => exact (u v).elim
  obtain ⟨x,t⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    (show ∃ z ∈ T.affine, (!T.line i.val c z) = true from ⟨_,g.aff_mem l,d⟩))
  have m := List.find?_some t
  refine ⟨⟨x,(g.aff _).mp (List.mem_of_find?_eq_some t)⟩,?_,t⟩
  exact fun s => by simp [(g.test _ _ _).mpr s] at m

end Ready

end QIso.Geometry.Incidence


import Quasigroup.SyntheticHorizon

/-! Directions at infinity and strict parallelism. A parallelism assertion certifies that neither segment has collapsed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}

def At (i j : Pt h) (p : Dir h) := On i.val j.val p.val

theorem At.ne (u : At i j p) : i ≠ j := by
  rintro rfl
  exact distinguished i p (on_self.mp u)

theorem At.swap (u : At i j p) : At j i p := On.swap u

theorem At.line (u : At i j p) : On i.val p.val j.val :=
  On.spin u (distinguished i p)

theorem dir_at (u : On i.val p.val j.val) (n : i ≠ j) : At i j p :=
  u.spin (mt Subtype.ext n)

theorem At.unique (u : At i j p) (w : At i j q) : p = q := by
  by_contra n
  have e : On p.val q.val i.val := on_left.change (mt Subtype.ext n) u w
  exact i.property (h.proper.2.1 p.property q.property e)

theorem end_of (n : i ≠ j) : ∃ p, At i j p := by
  obtain ⟨x,r,e⟩ := h.meets i.val i.property j.val
  exact ⟨⟨x,r⟩,dir_at e n⟩

theorem dir_same (u : At i j p) (w : At i k p) : On i.val j.val k.val :=
  w.line.sub on_left u

theorem At.through (u : At i j p) (t : On i.val j.val k.val) (n : i ≠ k) : At i k p :=
  On.change u (mt Subtype.ext n) on_left t

def Par (i j k l : Pt h) := ∃ p, At i j p ∧ At k l p

namespace Par

theorem refl (n : i ≠ j) : Par i j i j := by
  obtain ⟨p,t⟩ := end_of n
  exact ⟨p,t,t⟩

theorem symm (t : Par i j k l) : Par k l i j := by
  obtain ⟨p,u,v⟩ := t
  exact ⟨p,v,u⟩

theorem rev (t : Par i j k l) : Par j i l k := by
  obtain ⟨p,u,v⟩ := t
  exact ⟨p,u.swap,v.swap⟩

theorem send (t : Par i j k l) (z : At i j p) : At k l p := by
  obtain ⟨q,u,v⟩ := t
  exact u.unique z ▸ v

theorem trans (t : Par i j k l) (u : Par k l r s) : Par i j r s := by
  obtain ⟨p,y,z⟩ := t
  exact ⟨p,y,u.send z⟩

theorem ne (t : Par i j k l) : i ≠ j := by
  obtain ⟨_,u,_⟩ := t
  exact u.ne

theorem line (t : Par i j i k) : On i.val j.val k.val := by
  obtain ⟨_,u,v⟩ := t
  exact dir_same u v

end Par

theorem apart_pts (n : i ≠ j) : i.val ≠ j.val := mt Subtype.ext n

theorem off_line (i : Pt h) (x : P.X) : ∃ k : Pt h, ¬ On i.val x k.val :=
  away h ((P.R.cap _).trans (card_le_two.trans (by decide)))

end QIso.Geometry.Synthetic


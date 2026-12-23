import Quasigroup.SyntheticAction

/-! Dilatations form a group. If one point is fixed, each line through it is invariant. A displacement line is invariant as well. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}
variable {F G J : Equiv.Perm (Pt h)}

namespace Dilates

theorem one (h : Horizon P) : Dilates (1 : Equiv.Perm (Pt h)) :=
  fun _ _ => Par.refl

theorem mul (a : Dilates F) (b : Dilates G) : Dilates (F * G) :=
  fun _ _ n => (b n).trans (a (G.injective.ne n))

theorem inv (a : Dilates F) : Dilates F⁻¹ := by
  intro i j n
  have t := (a (F.symm.injective.ne n)).symm
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at t
  exact t

theorem fixed_line (a : Dilates F) (e : F i = i) (j : Pt h) : On i.val j.val (F j).val := by
  by_cases n : i = j
  · subst j
    rw [e]
    exact on_left
  have t := a n
  rw [e] at t
  exact t.line

theorem move_line (a : Dilates F) (n : i ≠ F i) (t : On i.val (F i).val j.val) :
    On i.val (F i).val (F j).val := by
  by_cases r : i = j
  · subst j
    exact on_right
  obtain ⟨p,u⟩ := end_of n
  have z := (a r).send (u.through t r)
  exact z.line.sub on_right u

theorem direction (a : Dilates F) (e : ∀ x, x ≠ F x) (i j : Pt h) :
    Par i (F i) j (F j) := by
  by_cases t : On i.val (F i).val j.val
  · obtain ⟨p,u⟩ := end_of (e i)
    exact ⟨p,u,On.change u (apart_pts (e j)) t (a.move_line (e i) t)⟩
  have n : i ≠ j := by rintro rfl; exact t on_left
  have m := F.injective.ne n
  obtain ⟨p,u,v⟩ := a n
  obtain ⟨x,g,r⟩ := cross (apart_pts (e i)) (apart_pts (e j)) u v
    (apart_pts n) (apart_pts m)
  by_cases s : x ∈ h.H
  · exact ⟨⟨x,s⟩,g,r⟩
  let z : Pt h := ⟨x,s⟩
  exact (e z (Subtype.ext (unique_meet t g (a.move_line (e i) (j := z) g) r
    (a.move_line (e j) (j := z) r)))).elim

end Dilates

def Along (p : Dir h) (F : Equiv.Perm (Pt h)) := ∀ j, On j.val p.val (F j).val

theorem Along.mul (a : Along p F) (b : Along p G) : Along p (F * G) :=
  fun i => (a (G i)).sub (b i) on_right

theorem Along.at_of (a : Along p F) (n : i ≠ F i) : At i (F i) p :=
  dir_at (a i) n

theorem Along.inv (a : Along p F) : Along p F⁻¹ := by
  intro j
  have t := a (F⁻¹ j)
  rw [Equiv.Perm.apply_inv_self] at t
  exact t.turn (distinguished j p).symm

end QIso.Geometry.Synthetic


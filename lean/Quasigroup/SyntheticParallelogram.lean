import Quasigroup.SyntheticTranslations

/-! A parallelogram has one fourth vertex. Translations in distinct directions commute, and every same-direction product still moves along that direction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}
variable {F G J : Equiv.Perm (Pt h)}

theorem At.not_on (n : p ≠ q) (i : Pt h) : ¬On i.val p.val q.val :=
  fun t => i.property (h.proper.2.1 q.property p.property (t.turn (mt Subtype.ext n)))

theorem Dilates.line (d : Dilates F) (u : On i.val p.val j.val) :
    On (F i).val p.val (F j).val := by
  by_cases n : i = j
  · subst j
    exact on_left
  exact ((d n).send (dir_at u n)).line

theorem commute_diff (n : p ≠ q) (d : Dilates F) (a : Along p F)
    (e : Dilates G) (b : Along q G) : F * G = G * F := by
  apply Equiv.ext
  intro i
  exact Subtype.ext (unique_meet (At.not_on n (G i)) (a (G i)) (e.line (a i))
    (d.line (b i)).swap (b (F i)).swap)

theorem Along.unique (a : Along p F) (b : Along q F) (w : F ≠ 1) : p = q := by
  by_contra n
  apply w
  apply Equiv.ext
  intro i
  by_contra y
  have z : i ≠ F i := Ne.symm y
  exact n ((a.at_of z).unique (b.at_of z))

theorem different (p : Dir h) :
    ∃ (T : translations h) (q : Dir h), p ≠ q ∧ Along q T.val ∧ T.val ≠ 1 := by
  obtain ⟨x,v⟩ := h.proper.2.2
  let i : Pt h := ⟨x,v⟩
  obtain ⟨j,r⟩ := off_line i p.val
  have n : i ≠ j := by rintro rfl; exact r on_left
  obtain ⟨q,u⟩ := end_of n
  obtain ⟨T,e,k⟩ := reaches u
  refine ⟨T,q,?_,k,?_⟩
  · rintro rfl
    exact r u.line
  intro z
  rw [z] at e
  exact n e

theorem third_direction (n : p ≠ q) (d : Dilates F) (a : Along p F)
    (e : Dilates G) (b : Along q G) (t : G ≠ 1) :
    ∃ r, p ≠ r ∧ Along r (F * G) := by
  have m : F * G ∈ translations h :=
    (translations h).mul_mem ⟨d,p,a⟩ ⟨e,q,b⟩
  obtain ⟨r,u⟩ := m.2
  refine ⟨r,?_,u⟩
  rintro rfl
  have y := a.inv.mul u
  rw [inv_mul_cancel_left] at y
  exact n (y.unique b t)

end QIso.Geometry.Synthetic


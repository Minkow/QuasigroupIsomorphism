import Quasigroup.PlaneMeet

/-! The incidence axioms inside a short support. Points are nonloops
modulo parallelism. Every statement is made using representatives. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {S T : Finset X}
    {a b c d e : X}

theorem Spans.turn (h : R.Spans S T) (le : R.r S ≤ R.r T) : R.Spans T S := by
  rw [spans_iff,union_comm,contained h]
  exact le_antisymm le h.bound

theorem unit_rank (h : ¬ R.Has ∅ e) : R.r {e} = 1 := by simpa using gain h
theorem Apart.two (h : R.Apart ∅ a b) : R.r {a,b} = 2 := by simpa using h.symm.rank

theorem line_unique (ab : R.Apart ∅ a b) (cd : R.Apart ∅ c d)
    (left : R.Has {a,b} c) (right : R.Has {a,b} d) :
    R.Has {a,b} e ↔ R.Has {c,d} e := by
  have h : R.Spans {a,b} {c,d} := by simpa [Spans] using And.intro left right
  have g := h.turn (by rw [ab.two,cd.two])
  exact ⟨fun z => z.replace g,fun z => z.replace h⟩

theorem through (ab : R.Apart ∅ a b) (cd : R.Apart ∅ c d) (he : ¬R.Has ∅ e)
    (left : R.Has {a,b} e) (right : R.Has {c,d} e) : R.r {a,c,b,d} ≤ 3 := by
  have cap := R.submod {e,a,b} {e,c,d}
  have hu := R.mono (show ({a,c,b,d} : Finset X) ⊆ {e,a,b} ∪ {e,c,d} by
    intro x hx
    simp only [mem_union,mem_insert,mem_singleton] at *
    tauto)
  have hl := R.mono (show ({e} : Finset X) ⊆ {e,a,b} ∩ {e,c,d} by simp)
  unfold Has at left right
  rw [left,right,ab.two,cd.two] at cap
  rw [unit_rank he] at hl
  omega

theorem Link.point (h : R.Link ∅ a b) (S : Finset X) : R.Has S a ↔ R.Has S b :=
  h.test (empty_subset _)

theorem Link.line (h : R.Link ∅ a b) : R.Has {a,c} e ↔ R.Has {b,c} e :=
  h.subst_arg (empty_subset _)

namespace Scene
variable [Fintype X] {h r n : ℕ} (D : R.Scene h r n)
    {P : Finset X} {a b c d e : R.Code h r}

theorem veblen (wide : 2 ≤ r) (small : P.card ≤ r)
    (ha : D.InFlat P a) (hb : D.InFlat P b) (hc : D.InFlat P c) (hd : D.InFlat P d)
    (ab : D.joint.Apart ∅ a b) (cd : D.joint.Apart ∅ c d)
    (ac : D.joint.Apart ∅ a c) (bd : D.joint.Apart ∅ b d)
    (he : ¬D.joint.Has ∅ e) (left : D.joint.Has {a,b} e) (right : D.joint.Has {c,d} e) :
    ∃ x, D.InFlat P x ∧ D.joint.Has {a,c} x ∧ D.joint.Has {b,d} x :=
  D.meet wide small ha hc hb hd ac bd (through ab cd he left right)

theorem flat_closed (ha : D.InFlat P a) (hb : D.InFlat P b)
    (e : D.joint.Has {a,b} c) (out : ¬ D.joint.Has ∅ c) : D.InFlat P c :=
  ⟨out,e.replace (by simpa [Spans] using And.intro ha.2 hb.2)⟩

theorem same_flat (link : D.joint.Link ∅ a b) : D.InFlat P a ↔ D.InFlat P b :=
  and_congr (not_congr (link.point _)) (link.point _)

end Scene
end QIso.Geometry.Rank

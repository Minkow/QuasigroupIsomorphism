import Quasigroup.SweepRetain

/-! Retain the same faithful base group through a prescribed new image, each equality test, and the last point color test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
namespace Run
variable {D : Run (Perm α) A B}
variable {J : Type t} [Group J]
namespace Good
variable (j : D.Good J)

include j

omit [Fintype α] in
theorem attach {x y : α} (hx : x ∉ A) (hy : y ∉ B) : (D.attach hx hy).Good J := by
  refine ⟨?_,j.2⟩
  intro g h u v t
  apply j.1 g h u v
  intro z
  apply Subtype.ext
  have e : add hx hy (D.map.act g u) (oldPoint x z) =
      add hx hy (D.map.act h v) (oldPoint x z) := t _
  rw [add_old,add_old] at e
  have h' := congrArg Subtype.val e
  exact h'

variable (m : Perm α → List (Perm α) → Bool)
  (ok : ∀ g A, m g A = true ↔ g ∈ groupOf A)

theorem step (P Q : Table α) : (D.step P Q m ok).Good J := by
  refine ⟨?_,j.2.sub (D.pre P Q m ok)⟩
  intro g h u v t
  apply j.1 g h (D.pre P Q m ok _ u) (D.pre P Q m ok _ v)
  intro z
  apply Subtype.ext
  have e := congrArg Subtype.val (t (tag (read P id) (.inl z)))
  rw [D.compute,D.compute] at e
  exact e

theorem tint (a : Ink α) : (D.tint m ok a).Good J := by
  refine ⟨?_,j.2.test D.map m ok (fits a) (rect a)⟩
  intro g h u v t
  have sub (g) (b : Has (D.tint m ok a).out g) : Has D.out g :=
    ((D.map.test_correct m _ ok (rect a) g).mp b).choose
  exact j.1 g h (sub _ u) (sub _ v) t

theorem build (P Q : Table α) (i : ℕ) : (D.build P Q m ok i).Good J := by
  induction i with
  | zero => exact j
  | succ i ih => exact (ih.step m ok P Q).reset

theorem expanded (P Q : Table α) : (D.expanded P Q m ok).Good J :=
  (j.build m ok P Q _).cast _ _

theorem complete (a : Ink α) (u : P.gen A = ↑H.S) (K : Stage Q) :
    Based J (D.complete u a K) := by
  unfold Run.complete
  split
  next v =>
    have h := ((j.expanded member member_ok P Q).cast u v).tint member member_ok a
    exact Motion.write_based _ h.1 h.2
  exact Based.empty J

end Good

end Run

end QIso.Sweep


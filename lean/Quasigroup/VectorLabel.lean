import Quasigroup.SharedRay

/-! A nonzero vector consists of its projective direction and a
marked interior point on the line to the appropriate reference. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective
open Geometry Geometry.Rank Finset
universe u
variable {X : Type u} [DecidableEq X] {B : Frame X} {d : X} {S T : Finset X}

namespace Frame

abbrev Mark (B : Frame X) (d : X) := {e : X // B.N.Interior ∅ (B.ref d) d e}
abbrev Label (B : Frame X) := Option (Σ d : X, B.Mark d)

def In (B : Frame X) (S : Finset X) : B.Label → Prop
  | none => True
  | some ⟨d,_⟩ => d ∈ S

theorem In.up {z : B.Label} (h : B.In S z) (le : S ⊆ T) : B.In T z := by
  rcases z with _|⟨d,m⟩
  · trivial
  exact le h

end Frame

namespace Patch
variable {F : Patch B} {x y : F.V} {l z : B.Label}

theorem b_exists (F : Patch B) :
    ∃ w, F.Ray B.b w ∧ F.Ray B.c (F.f B.a+w) :=
  F.origin.mark_exists (F.frame B.second) B.refMark

def second (F : Patch B) : F.V := F.b_exists.choose

theorem baseline (F : Patch B) : F.Ray B.b F.second ∧ F.Ray B.c (F.f B.a+F.second) :=
  F.b_exists.choose_spec

def reference (F : Patch B) (d : X) := if d = B.a then F.second else F.f B.a

theorem ref_ray (F : Patch B) (d : X) : F.Ray (B.ref d) (F.reference d) := by
  unfold reference Frame.ref
  split
  · exact F.baseline.1
  · exact F.origin

def Placed (F : Patch B) : B.Label → F.V → Prop
  | none, v => v = 0
  | some ⟨d,m⟩, v => F.Ray d v ∧ F.Ray m.val (F.reference d+v)

theorem Placed.zero (F : Patch B) : F.Placed none 0 := rfl

theorem Placed.inside (h : F.Placed l x) : B.In F.area l := by
  rcases l with _|⟨d,m⟩
  · trivial
  exact h.1.mem

theorem Placed.zero_iff (h : F.Placed l x) : x = 0 ↔ l = none := by
  rcases l with _|⟨d,m⟩
  · exact iff_of_true h rfl
  exact iff_of_false h.1.ne (by simp)

theorem Placed.unique (h : F.Placed l x) (q : F.Placed l y) : x = y := by
  rcases l with _|⟨d,m⟩
  · exact (show x = 0 from h).trans (show y = 0 from q).symm
  exact (F.ref_ray d).mark_unique (B.other d) h.1 q.1 h.2 q.2

theorem Placed.same_label (h : F.Placed l x) (q : F.Placed z x) : l = z := by
  rcases l with _|⟨d,m⟩
  · exact (q.zero_iff.mp h).symm
  rcases z with _|⟨e,n⟩
  · exact h.zero_iff.mp q
  have eq := h.1.same q.1
  subst e
  have me : m = n := Subtype.ext (h.2.same q.2)
  rw [me]

theorem place (F : Patch B) (hl : B.In F.area l) : ∃ x, F.Placed l x := by
  rcases l with _|⟨d,m⟩
  · exact ⟨0,rfl⟩
  exact (F.ref_ray d).mark_exists hl m.property

def eval (F : Patch B) (l : B.Label) := if h : B.In F.area l then (F.place h).choose else 0

theorem eval_placed (F : Patch B) (hl : B.In F.area l) : F.Placed l (F.eval l) := by
  rw [eval,dif_pos hl]
  exact (F.place hl).choose_spec

theorem Placed.eval_eq (h : F.Placed l x) : F.eval l = x := (F.eval_placed h.inside).unique h

theorem eval_zero (F : Patch B) : F.eval none = 0 := (Placed.zero F).eval_eq

theorem Placed.direction (h : F.Placed l x) (hx : F.Ray d x) :
    ∃ m : B.Mark d, l = some ⟨d,m⟩ := by
  rcases l with _|⟨e,n⟩
  · exact (hx.ne h).elim
  have eq := h.1.same hx
  subst e
  exact ⟨n,rfl⟩

theorem exists_label (F : Patch B) (x : F.V) : ∃ l, F.Placed l x := by
  by_cases e : x = 0
  · exact ⟨none,e⟩
  obtain ⟨d,hd⟩ := F.ray_of_ne e
  have a := F.ref_ray d
  obtain ⟨m,hm⟩ := F.ray_of_ne (a.independent hd (B.other d)).sum_ne
  exact ⟨some ⟨d,⟨m,a.sum_mark hd hm (B.other d)⟩⟩,hd,hm⟩

def encode (F : Patch B) (x : F.V) := (F.exists_label x).choose

theorem encode_placed (F : Patch B) (x : F.V) : F.Placed (F.encode x) x :=
  (F.exists_label x).choose_spec

theorem Placed.encode_eq (h : F.Placed l x) : F.encode x = l := (F.encode_placed x).same_label h

theorem Ray.label_in (h : F.Ray d x) (mem : d ∈ S) : B.In S (F.encode x) := by
  obtain ⟨m,eq⟩ := (F.encode_placed x).direction h
  rw [eq]
  exact mem

end Patch
end QIso.Projective

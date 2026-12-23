import Quasigroup.FollowView

/-! An orbit-set image is exactly a unary color constraint. A list of individual guesses can be imposed simultaneously. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}

omit [Fintype α]
def mark (H : Stage P) (K : Stage Q) (A : Finset H.Orbits) (B : Finset K.Orbits) : Ink α :=
  Ink.color {x | H.index x ∈ A} {y | K.index y ∈ B}

variable (j : H.Arrow K)

theorem mark_iff {A : Finset H.Orbits} {B : Finset K.Orbits} :
    j.e ∈ (mark H K A B).accepts ↔ A.image j.action = B := by
  change (∀ x, H.index x ∈ A ↔ K.index (j.e x) ∈ B) ↔ _
  constructor
  · intro a
    ext i
    obtain ⟨r,rfl⟩ := j.action.surjective i
    obtain ⟨x,rfl⟩ := H.onto r
    exact (show j.action (H.index x) ∈ A.image j.action ↔ H.index x ∈ A by simp).trans (a x)
  intro e x
  rw [← e,← j.name]
  simp

def named (H : Stage P) (K : Stage Q) (i : H.Orbits) (u : K.Orbits) : Ink α :=
  mark H K {i} {u}

theorem named_iff {i : H.Orbits} {u : K.Orbits} :
    j.e ∈ (named H K i u).accepts ↔ j.action i = u := by
  rw [named,mark_iff,image_singleton,singleton_inj]

def specify (H : Stage P) (K : Stage Q) {I : Type v} (a : I → H.Orbits) (b : I → K.Orbits) :=
  Ink.every fun i => named H K (a i) (b i)

theorem specify_iff {I : Type v} {a : I → H.Orbits} {b : I → K.Orbits} :
    j.e ∈ (specify H K a b).accepts ↔ ∀ i, j.action (a i) = b i :=
  forall_congr' fun _ => named_iff j

end QIso.Follow


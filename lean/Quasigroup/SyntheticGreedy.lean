import Quasigroup.SyntheticHorizon

/-! A one-pass construction of an affine horizon. A trial cone that fills the point set stays full when the current set grows. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}

theorem cone_mono (e : S ⊆ T) (x : P.X) : cone x S ⊆ cone x T := by
  intro y t
  obtain ⟨z,i,m⟩ := cone_iff.mp t
  exact cone_iff.mpr ⟨z,e i,m⟩

def trial (x : P.X) (S : Finset P.X) :=
  if cone x S = univ then S else cone x S

theorem trial_grows (x : P.X) (S : Finset P.X) : S ⊆ trial x S := by
  unfold trial
  split
  · exact Subset.refl _
  exact fun _ => into_cone x

theorem trial_proper (x : P.X) (t : Proper S) : Proper (trial x S) := by
  unfold trial
  split
  · exact t
  next n =>
    obtain ⟨a,b⟩ := t.1
    refine ⟨⟨a,into_cone x b⟩,t.2.1.cone _,?_⟩
    by_contra! all
    exact n (eq_univ_iff_forall.mpr all)

def scan (S : Finset P.X) : List P.X → Finset P.X
  | [] => S
  | x::xs => scan (trial x S) xs

theorem scan_law (t : Proper S) (L : List P.X) :
    Proper (scan S L) ∧ S ⊆ scan S L ∧
      ∀ x ∈ L, x ∉ scan S L → cone x (scan S L) = univ := by
  induction L generalizing S with
  | nil => exact ⟨t,Subset.refl _,by simp⟩
  | cons x L ih =>
    obtain ⟨p,b,k⟩ := ih (trial_proper x t)
    have u := Subset.trans (trial_grows x S) b
    refine ⟨p,u,?_⟩
    intro y w v
    rcases List.mem_cons.mp w with rfl|j
    · have m : cone y S = univ := by
        by_contra a
        apply v
        apply b
        obtain ⟨i,n⟩ := t.1
        rw [trial,if_neg a]
        exact apex y n
      have s := cone_mono u y
      rw [m] at s
      exact Subset.antisymm (subset_univ _) s
    exact k y j v

def chosen (x : P.X) : Horizon P := by
  let L := (univ : Finset P.X).toList
  have t := scan_law (proper_single x) L
  refine ⟨scan {x} L,t.1,fun i u y => cone_iff.mp ?_⟩
  rw [t.2.2 i (by simp [L]) u]
  exact mem_univ _

end QIso.Geometry.Synthetic


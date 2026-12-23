import Quasigroup.ClusterRename

/-! The two relabeled rank graphs have matching equivalence classes. Their diameter certificate is invariant. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable {U : Type w} [AddCommGroup U] {V : Type t} [AddCommGroup V]
  (a : X ≃+ U) (b : Y ≃+ V) {A F : Finset (X →+ Y)} {B C : Finset (U →+ V)}
  {R : ℕ}
variable (h : Paired a b A B)
include h

def relabel (h : Paired a b A B) : A ≃ B :=
  (act a b).toEquiv.subtypeEquiv h

theorem path {f g : A} (u : linked R f g) :
    linked R (relabel a b h f) (relabel a b h g) := by
  induction u with
  | rel i j v =>
    apply Relation.EqvGen.rel
    change volume (act a b i.val - act a b j.val) ≤ _
    rw [change_basis]
    exact v
  | refl i => exact .refl _
  | symm i j _ ih => exact .symm _ _ ih
  | trans i j k _ _ ih jh => exact .trans _ _ _ ih jh

theorem path_iff {f g : A} :
    linked R f g ↔ linked R (relabel a b h f) (relabel a b h g) := by
  refine ⟨path a b h,fun v => ?_⟩
  have w := path a.symm b.symm (turn a b h) v
  have e (z : A) : relabel a.symm b.symm (turn a b h) (relabel a b h z) = z :=
    Subtype.ext ((act a b).symm_apply_apply z.val)
  rwa [e,e] at w

theorem piece_pair (f : A) (R : ℕ) :
    Paired a b (piece R f) (piece R (relabel a b h f)) := by
  intro L
  rw [slot_iff,slot_iff]
  constructor
  · rintro ⟨g,u,rfl⟩
    exact ⟨_,path a b h u,rfl⟩
  rintro ⟨k,u,v⟩
  obtain ⟨g,rfl⟩ := (relabel a b h).surjective k
  exact ⟨g,(path_iff a b h).mpr u,(act a b).injective v⟩

theorem match_part (g : F ∈ parts A R) :
    ∃ C ∈ parts B R, Paired a b F C := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp g
  exact ⟨_,mem_image_of_mem _ (mem_attach _ _),piece_pair a b h f R⟩

end QIso.Cluster


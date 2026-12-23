import Quasigroup.ClusterChain

/-! Every connected component has diameter at most 4r times the original rank cutoff. The covering balls are needed only in the proof. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  [Fintype X]
variable {K : Type s} [Field K] [Module K Y] {R d r : ℕ} {A : Finset (X →+ Y)}
  {B : Fin d → X →+ Y}
variable {v : A → Fin d → K} (near : ∀ f : A, volume (f.val - combo K B (v f)) ≤ R)
include near

omit near [Fintype X] in
theorem pieces_close {S : Finset (X →+ Y)} {f g : X →+ Y}
    (m : S ∈ parts A R) (a : f ∈ S) (b : g ∈ S) :
    ∃ x y : A, linked R x y ∧ x.val = f ∧ y.val = g := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp m
  obtain ⟨x,hx,rfl⟩ := slot_iff.mp a
  obtain ⟨y,hy,rfl⟩ := slot_iff.mp b
  exact ⟨x,y,.trans _ _ _ (.symm _ _ hx) hy,rfl,rfl⟩

theorem part_count [Fintype K] : (parts A R).card ≤ Fintype.card K^d := by
  have rep (S : ↥(parts A R)) : ∃ x : A, piece R x = S.val := by
    obtain ⟨x,_,a⟩ := mem_image.mp S.property
    exact ⟨x,a⟩
  choose rep h using rep
  have inj : Function.Injective (v ∘ rep) := by
    intro S T e
    apply Subtype.ext
    rw [← h,← h]
    exact connected (clique near e)
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective _ inj

def Tight (A : Finset (X →+ Y)) (p r R : ℕ) : Prop :=
  (parts A R).card < p^r ∧
    ∀ S ∈ parts A R, ∀ f ∈ S, ∀ g ∈ S, volume (f-g) ≤ R^(4*r)

omit near in
theorem compress {p : ℕ} [Fact p.Prime] [Module (ZMod p) Y]
    (pos : 0 < R) (h : Excluded p A r R) : Tight A p r R := by
  obtain ⟨d,hd,C,w⟩ := cover h
  choose v hv using fun f : A => w _ f.property
  have cap := part_count hv
  rw [ZMod.card] at cap
  refine ⟨cap.trans_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hd),?_⟩
  intro S e f u g t
  obtain ⟨x,y,hx,rfl,rfl⟩ := pieces_close e u t
  exact (diameter hv pos hx).trans (Nat.pow_le_pow_right pos (by omega))

end QIso.Cluster


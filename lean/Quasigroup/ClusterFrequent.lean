import Quasigroup.ClusterInvariant
import Quasigroup.SparseNatural

/-! Frequencies, the set of surviving graphs and the uncovered prefix commute with independent relabelings. -/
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
open Energy
variable {D : X → Finset Y} {D' : U → Finset V}
  (rel : ∀ x y, y ∈ D x ↔ b y ∈ D' (a x))
include rel
variable [Fintype X] [Fintype U] [Fintype Y] [Fintype V]
  (τ : ℝ)

theorem intercept (L : X →+ Y) (c : Y) :
    c ∈ Sparse.frequent D τ L ↔ b c ∈ Sparse.frequent D' τ (act a b L) := by
  have u := Interpolate.count_equiv a b rel (f := fun x => L x+c)
    (g := fun x => act a b L x + b c) (fun x => by dsimp only; rw [square,map_add])
  rw [Sparse.popular_iff,Sparse.popular_iff,← Interpolate.frequency,← Interpolate.frequency,
    u,Fintype.card_congr a.toEquiv]

variable (m : Paired a b A B)
include m

theorem frequent_change :
    carries b.toEquiv (Sparse.values D A τ) (Sparse.values D' B τ) := by
  intro y
  rw [Sparse.values,Sparse.values,mem_biUnion,mem_biUnion]
  constructor
  · rintro ⟨g,h,u⟩
    obtain ⟨f,rfl⟩ := (act a b).surjective g
    exact ⟨f,(m f).mpr h,(intercept a b rel τ f y).mpr u⟩
  rintro ⟨f,h,u⟩
  exact ⟨_,(m f).mp h,(intercept a b rel τ f y).mp u⟩

theorem keep_change :
    Paired a b (Sparse.keep D A τ) (Sparse.keep D' B τ) := by
  intro L
  have t := intercept a b rel τ L 0
  rw [map_zero] at t
  rw [Sparse.keep,Sparse.keep,mem_filter,mem_filter,m L,t]

omit [Fintype X] [Fintype Y] [Fintype U] [Fintype V] in
theorem next_change (x : X) :
    Sparse.pending D' B (a x) ↔ Sparse.pending D A x :=
  Sparse.equivariant D A D' B a b (fun y z => (rel y z).symm) (fun L => (m L).symm) x

end QIso.Cluster


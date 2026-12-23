import Quasigroup.ClusterInspections
import Quasigroup.ClusterInvariant

/-! The two observed sets and their projections transport when the named tuples are transported. Neither check uses an order on unnamed group elements. -/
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

omit rel in
theorem box_change {J : Type j} [Fintype J] {p : ℕ} [Fact (Nat.Prime p)]
    (x : J → X) (z : J → ZMod p) : a (box x z) = box (a ∘ x) z := by
  simp only [box,map_sum,map_nsmul,Function.comp_apply]

theorem seen {I : Type i} [Fintype I] {J : Type j} [Fintype J] (p : ℕ)
    [Fact (Nat.Prime p)] (x : J → X) (y : I → X) :
    carries b.toEquiv (observed D p x y) (observed D' p (a ∘ x) (a ∘ y)) := by
  intro z
  simp only [observed,mem_biUnion,mem_univ,true_and]
  apply exists_congr
  intro u
  rw [rel,map_add,box_change]
  rfl

theorem cells {I : Type i} [Fintype I] (U : Board I X) :
    carries b.toEquiv (panel D U) (panel D' (a ∘ U.1,a ∘ U.2)) := by
  intro z
  simp only [panel,mem_biUnion,mem_univ,true_and]
  apply exists_congr
  intro u
  rw [rel,atCell,atCell,map_add]
  rfl

omit rel in
theorem projects {P : Finset X} {Q : Finset U}
    (e : carries a.toEquiv P Q) (f : X →+ Y) (g : U →+ V) (h : ∀ x, b (f x) = g (a x)) :
    carries b.toEquiv (P.image f) (Q.image g) := by
  intro y
  rw [mem_image,mem_image]
  constructor
  · rintro ⟨u,m,k⟩
    obtain ⟨x,rfl⟩ := a.surjective u
    exact ⟨x,(e x).mp m,b.injective ((h x).trans k)⟩
  rintro ⟨x,m,rfl⟩
  exact ⟨a x,(e x).mpr m,(h x).symm⟩

end QIso.Cluster


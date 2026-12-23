import Quasigroup.ClusterRename

/-! Characters on isomorphic domains are compared using any additive equivalence of the residue groups. -/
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
variable [Fintype X] [Fintype U] [DecidableEq X] [DecidableEq U]
  {xs : List X} {us : List U} {P : Finset (X × Y)} {Q : Finset (U × V)}
  {M : AddSubgroup (X × Y)} {N : AddSubgroup (U × V)}
  (c : ZMod (Fintype.card X) ≃+ ZMod (Fintype.card U))
  (fx : ∀ x, x ∈ xs) (fu : ∀ u, u ∈ us)
  (d : Median.Names P M) (k : Median.Names Q N)
  (e : ∀ x y, (x,y) ∈ P ↔ (a x,b y) ∈ Q)
include fx fu d k e

theorem test_forward {f : X → ZMod (Fintype.card X)} {g : U → ZMod (Fintype.card U)}
    (z : ∀ x, g (a x) = c (f x)) (h : f ∈ Median.tests xs P) :
    g ∈ Median.tests us Q := by
  obtain ⟨L,rfl,t⟩ := (Median.test_iff fx d _).mp h
  refine (Median.test_iff fu k _).mpr ⟨act a c L,?_,?_⟩
  · ext u
    obtain ⟨x,rfl⟩ := a.surjective u
    exact (square _ _ _ _).trans (z x).symm
  intro u m
  obtain ⟨v,w⟩ := (Median.mem_domain N u).mp m
  obtain ⟨x,rfl⟩ := a.surjective u
  obtain ⟨y,rfl⟩ := b.surjective v
  have s : (x,y) ∈ M := (d _).mp ((e _ _).mpr ((k _).mpr w))
  have r : L x = 0 := t ((Median.mem_domain M x).mpr ⟨y,s⟩)
  rw [AddMonoidHom.mem_ker,square,r,map_zero]

theorem dual_iff {f : X → ZMod (Fintype.card X)} {g : U → ZMod (Fintype.card U)}
    (z : ∀ x, g (a x) = c (f x)) :
    f ∈ Median.tests xs P ↔ g ∈ Median.tests us Q := by
  refine ⟨test_forward a b c fx fu d k e z,
    test_forward a.symm b.symm c.symm fu fx k d ?_ ?_⟩
  · intro u v
    rw [e,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  intro u
  obtain ⟨x,rfl⟩ := a.surjective u
  rw [z,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]

end QIso.Cluster


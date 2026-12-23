import Quasigroup.BatchWalkFive

/-! The failure occurs in the actual equality predicates of the bounded scan, with one old point and one new root. -/
set_option autoImplicit false
namespace QIso.BatchWalk
open Glue Grow BatchSeed
namespace Five

theorem compatible {A : Set M} (k : A ⊆ ↑half) {f : M → M} (h : Set.EqOn f id A) :
    agrees plus change f A ∧ Set.EqOn (lift plus change f A) id (more plus A) := by
  have v (x : Letter A) : read change f x = read plus id x := by
    rcases x with x|⟨x,y⟩
    · exact h x.property
    exact (congrArg₂ change.mul (h x.property) (h y.property)).trans
      (equal x.val (k x.property) y.val).symm
  have t : agrees plus change f A := by
    intro x y
    rw [v,v]
  refine ⟨t,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (eval t x).trans (v x)

theorem sharp :
    passes plus change ↑seed id 2 ∧ ¬passes plus change ↑seed id 3 := by
  have sub : (↑seed : Set M) ⊆ ↑half := Finset.coe_subset.mpr (by decide)
  obtain ⟨k,r⟩ := stop plus old.1 new.1
  have first := compatible sub (Set.eqOn_refl id _)
  have second := compatible k.subset (f := scan plus change ↑seed id 1) first.2
  constructor
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact first.1
    exact second.1
  intro ok
  have m (x : M) : x ∈ layer plus ↑seed 2 := by rw [r]; trivial
  let a : Letter (layer plus ↑seed 2) := .inl ⟨3,m 3⟩
  let b : Letter (layer plus ↑seed 2) := .inr (⟨3,m 3⟩,⟨0,m 0⟩)
  have bad := (ok 2 (by decide) a b).mp (show (3 : M) = plus.mul 3 0 by decide)
  have done : Set.EqOn (scan plus change ↑seed id 2) id (layer plus ↑seed 2) := second.2
  change scan plus change ↑seed id 2 3 =
    change.mul (scan plus change ↑seed id 2 3) (scan plus change ↑seed id 2 0) at bad
  rw [done (m 3),done (m 0)] at bad
  exact failed ((show plus.mul 3 0 = 3 by decide).trans bad)

end Five
end QIso.BatchWalk


import Quasigroup.ProperPartition

/-! A failed search over pairs is a certificate of maximality among
proper invariant equivalences. The construction can be applied to
intransitive actions as well. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
variable [DecidableEq X] {S : List G} {D : Finset X} {R : Finset (X × X)}

variable {U : List X}

theorem last_test (proper : Proper S U.toFinset R) (h : coarsen S U R = R) :
    probe S U R = none := by
  rw [coarsen] at h
  cases e : probe S U R with
  | none => rfl
  | some p =>
    obtain ⟨m,n,_⟩ := accepted e
    have i := sat_contains S (insert_subset_iff.mpr ⟨m,proper.sub⟩)
    rw [e] at h
    change saturate S U.toFinset (insert p R) = R at h
    rw [h] at i
    exact False.elim (n (i (mem_insert_self _ _)))

theorem maximal_of_last (proper : Proper S U.toFinset R) (h : coarsen S U R = R) :
    Maximal S U.toFinset R := by
  refine ⟨proper,?_⟩
  intro W part sub
  apply Finset.Subset.antisymm _ sub
  rintro ⟨x,y⟩ m
  by_contra no
  have good : saturate S U.toFinset (insert (x,y) R) ⊆ W :=
    least_part part.toPartition (insert_subset_iff.mpr ⟨m,sub⟩)
  have ne : saturate S U.toFinset (insert (x,y) R) ≠ U.toFinset ×ˢ U.toFinset :=
    fun eq => part.separate (Finset.Subset.antisymm part.sub (eq ▸ good))
  have pair : (x,y) ∈ U.product U :=
    List.mem_product.mpr ⟨List.mem_toFinset.mp (part.left m),List.mem_toFinset.mp (part.right m)⟩
  exact List.find?_eq_none.mp (last_test proper h) (x,y) pair (decide_eq_true ⟨no,ne⟩)

def relation (S : List G) (U : List X) :=
  growSet (coarsen S U) (U.toFinset ×ˢ U.toFinset).card U.toFinset.diag

theorem maximal (inv : Invariant S U.toFinset) (size : 1 < U.toFinset.card) :
    Maximal S U.toFinset (relation S U) := by
  have h := stable_growth (coarsen S U) (Proper S U.toFinset)
    (fun _ h => h.sub) (fun _ h => (improves inv h).1) (fun _ h => (improves inv h).2)
    (diagonal inv size) (U.toFinset ×ˢ U.toFinset).card (Nat.le_add_left _ _)
  exact maximal_of_last h.1 h.2

end QIso.Soluble

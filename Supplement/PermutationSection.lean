import Supplement.DeletedSimple

/-!
# Subquotients of the permutation representation

A constituent is presented by a stable subspace and a surjection.
Neither the augmentation space nor the constant submodule is prescribed.
The action on the letters need only contain the alternating group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Deletion
open Module Moving Subgroup
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {K : Type w} [Field K] [Module K V] {I : Type t} [Fintype I]
  {ρ : G →* AddAut V} {σ : G →* Equiv.Perm I} {U : Submodule K (I → K)}
  {π : U →ₗ[K] V}

structure Section (ρ : G →* AddAut V) (σ : G →* Equiv.Perm I)
    (U : Submodule K (I → K)) (π : U →ₗ[K] V) : Prop where
  even : alternatingGroup I ≤ σ.range
  onto : Function.Surjective π
  act : ∀ (g : G) (x : U), ∃ y : U, (∀ i, y.val i = x.val ((σ g).symm i)) ∧
    π y = ρ g (π x)

theorem moves (q : Quasi G) (faith : Function.Injective ρ) :
    ∃ g v, ρ g v ≠ v := by
  letI := q.simple
  letI := (QuotientGroup.mk'_surjective (center G)).nontrivial
  obtain ⟨g,ng⟩ := exists_ne (1 : G)
  by_contra! h
  exact ng (faith ((AddEquiv.ext (h g)).trans (map_one ρ).symm))

theorem no_fixed (d : Dense ρ K) (nontriv : ∃ g v, ρ g v ≠ v)
    (v : V) (h : ∀ g, ρ g v = v) : v = 0 := by
  let T : AddSubgroup V := {
    carrier := {x | ∀ g, ρ g x = x}
    zero_mem' := fun g => map_zero _
    add_mem' := fun {x y} a b g => (map_add _ _ _).trans (congrArg₂ (· + ·) (a g) (b g))
    neg_mem' := fun {x} a g => (map_neg _ _).trans (congrArg Neg.neg (a g)) }
  have st : ∀ g, ∀ x ∈ T, ρ g x ∈ T := by
    intro g x hx
    rw [show ρ g x = x from hx g]
    exact hx
  by_contra ne
  obtain ⟨g,w,hw⟩ := nontriv
  exact hw (d.spans T st (x := v) h ne w g)

namespace Section
variable (s : Section ρ σ U π)
include s

theorem letters (dim : 35 < finrank K V) : 5 ≤ Fintype.card I := by
  have t := (LinearMap.finrank_range_le π).trans U.finrank_le
  rw [LinearMap.range_eq_top.mpr s.onto,finrank_top,finrank_pi] at t
  omega

theorem constants (d : Dense ρ K) (mv : ∃ g v, ρ g v ≠ v) (x : U)
    (h : ∀ i j, x.val i = x.val j) : π x = 0 := by
  apply no_fixed d mv
  intro g
  obtain ⟨y,ey,t⟩ := s.act g x
  have eq : y = x := Subtype.ext (funext fun i => (ey i).trans (h _ _))
  rw [←t,eq]

theorem nonzero (mv : ∃ g v, ρ g v ≠ v) :
    ∃ x : Aug K I, ∃ h : x.val ∈ U, π ⟨x.val,h⟩ ≠ 0 := by
  obtain ⟨g,v,hv⟩ := mv
  obtain ⟨x,rfl⟩ := s.onto v
  obtain ⟨y,hy,t⟩ := s.act g x
  have m : (y-x).val ∈ Aug K I := by
    apply LinearMap.mem_ker.mpr
    rw [Submodule.coe_sub,map_sub,sub_eq_zero]
    change ∑ i, y.val i = ∑ i, x.val i
    simp_rw [hy]
    exact (σ g).symm.sum_comp x.val
  refine ⟨⟨_,m⟩,(y-x).property,?_⟩
  change π (y-x) ≠ 0
  rwa [map_sub,t,sub_ne_zero]

theorem aug_le (dim : 35 < finrank K V) (d : Dense ρ K)
    (mv : ∃ g v, ρ g v ≠ v) : Aug K I ≤ U := by
  let W := U.comap (Aug K I).subtype
  have stable : Invariant W := by
    intro τ h x hx
    obtain ⟨g,rfl⟩ := s.even (Equiv.Perm.mem_alternatingGroup.mpr h)
    obtain ⟨y,hy,_⟩ := s.act g ⟨x.val,hx⟩
    change (fun i => x.val ((σ g).symm i)) ∈ U
    rw [←show y.val = (fun i => x.val ((σ g).symm i)) from funext hy]
    exact y.property
  obtain ⟨z,m,n⟩ := s.nonzero mv
  have t : ¬∀ i j, z.val i = z.val j := mt (s.constants d mv ⟨_,m⟩) n
  push_neg at t
  obtain ⟨i,j,ne⟩ := t
  have top := large_subspace (s.letters dim) stable (x := z) m ne
  intro x hx
  exact show (⟨x,hx⟩ : Aug K I) ∈ W by rw [top]; trivial

end Section
end QIso.Supplement.Deletion

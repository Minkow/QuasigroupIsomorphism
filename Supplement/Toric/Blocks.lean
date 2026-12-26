import Supplement.Toric.Labels
import Supplement.Abelian.Cubic

/-!
# Projectors from independently invertible cubic blocks

For an operator X of order three, X - X⁻¹ is the projector onto
its moving part in characteristic two. Inverting any block fixes all
these projectors. The double difference of a pair is their product.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Toric
open Commuting
universe u v w
variable {V : Type u} [AddCommGroup V] {G : Type v} [Group G] {I : Type w}

structure Cubes (R : G →* Ops V) (a x : I → G) : Prop where
  per : ∀ i, a i ^ 3 = 1
  comm : ∀ i j, Commute (a i) (a j)
  inv : ∀ i, MulAut.conj (x i) (a i) = (a i)⁻¹
  other : ∀ i j, i ≠ j → Commute (x i) (a j)
  both : ∀ i j, i ≠ j → Commute (x i) (x j)
  m : ∀ i j, i ≠ j → ¬ Apart R (a i) (a j)

def proj (R : G →* Ops V) (a : I → G) (i : I) := R (a i) - R (a i)⁻¹
def ringOf (R : G →* Ops V) (a : I → G) := Subring.closure (Set.range fun i => R (a i))

variable {R : G →* Ops V} {a x : I → G} {i j k : I}

theorem member (R : G →* Ops V) (a : I → G) (i : I) : R (a i) ∈ ringOf R a :=
  Subring.subset_closure ⟨i,rfl⟩

namespace Cubes
variable {R : G →* Ops V} {a x : I → G} {i j k : I}
variable [CharP (Ops V) 2] (c : Cubes R a x)
include c

omit [CharP (Ops V) 2] in
theorem mem_proj (i : I) : proj R a i ∈ ringOf R a := by
  have t : (a i)⁻¹ = a i*a i :=
    inv_eq_of_mul_eq_one_right (by rw [←mul_assoc,←sq,←pow_succ,c.per])
  rw [proj,t,map_mul]
  exact (ringOf R a).sub_mem (member R a i) ((ringOf R a).mul_mem (member R a i) (member R a i))

theorem fixed (i j : I) : cut R (x i) (proj R a j) = 0 := by
  by_cases d : i = j
  · subst j
    rw [proj,map_sub,cut_apply,cut_apply,map_inv (MulAut.conj (x i)),
      c.inv,inv_inv,sub_eq_zero,←neg_sub (R (a i)⁻¹) (R (a i)),CharTwo.neg_eq]
  rw [proj,map_sub,cut_fixed R (c.other i j d),cut_fixed R (c.other i j d).inv_right,sub_zero]

omit [CharP (Ops V) 2] in
theorem value (i : I) : cut R (x i) (R (a i)) = proj R a i := by rw [cut_apply,c.inv,proj]

omit [CharP (Ops V) 2] in
theorem pair (ij : i ≠ j) :
    pairCut R (x i) (x j) (R (a i * a j)) = proj R a i * proj R a j := by
  rw [cut_product R (c.other i j ij) (c.other j i ij.symm) (c.both i j ij),c.inv,c.inv]
  rfl

omit [CharP (Ops V) 2] in
theorem pair_ne (ij : i ≠ j) : proj R a i * proj R a j ≠ 0 := by
  rw [←c.pair ij]
  exact cubic_read (c.per i) (c.per j) (c.comm i j) (c.m i j ij) (c.inv i) (c.inv j)
    (c.other i j ij) (c.other j i ij.symm) (c.both i j ij)

omit [CharP (Ops V) 2] in
theorem single_ne [Nontrivial I] (i : I) : proj R a i ≠ 0 := by
  obtain ⟨j,n⟩ := exists_ne i
  intro z
  exact c.pair_ne n (by rw [z,mul_zero])

theorem single_off (k : I) :
    pairCut R (x i) (x j) (R (a k)) = 0 := by
  by_cases d : j = k
  · subst k
    rw [pairCut,AddMonoidHom.comp_apply,c.value,c.fixed]
  rw [pairCut,AddMonoidHom.comp_apply,cut_fixed R (c.other _ _ d),map_zero]

omit [CharP (Ops V) 2] in
theorem edge_off (ij : i ≠ j) (u v : I)
    (d : (u ≠ i ∧ v ≠ i) ∨ (u ≠ j ∧ v ≠ j)) :
    pairCut R (x i) (x j) (R (a u * a v)) = 0 :=
  cut_zero R (c.both i j ij)
    (d.imp (fun z => (c.other i u z.1.symm).mul_right (c.other i v z.2.symm))
      (fun z => (c.other j u z.1.symm).mul_right (c.other j v z.2.symm)))

theorem size [Finite V] : Nat.card (ringOf R a) ≤ Nat.card V := by
  refine Commuting.bound _ 2 ?_ (by decide : 0 < 3) (by decide) ?_
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    exact (c.comm s t).map R
  rintro _ ⟨t,rfl⟩
  rw [←map_pow,c.per,map_one]

end Cubes
end QIso.Supplement.Toric

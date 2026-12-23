import Quasigroup.RadicalFree

/-!
# Using kernels as names for the simple factors

All nonabelian simple quotients are indexed by their kernels. This
removes duplicate descriptions of a quotient without identifying
isomorphic factors with different kernels.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Diagonal Equiv
universe u

structure Coordinate (U : Type u) [Group U] where
  K : Subgroup U
  [normal : K.Normal]
  [simple : IsSimpleGroup (U ⧸ K)]
  nonab : Nonabelian (U ⧸ K)

attribute [instance] Coordinate.normal Coordinate.simple

namespace Coordinate
variable {U V : Type u} [Group U] [Group V]

theorem ext {i j : Coordinate U} (e : i.K = j.K) : i = j := by
  cases i
  cases j
  cases e
  rfl

instance [Finite U] : Fintype (Coordinate U) := by
  letI : Finite (Subgroup U) := Finite.of_injective
    (fun K : Subgroup U => (K : Set U)) SetLike.coe_injective
  letI := Finite.of_injective (K (U := U)) (fun _ _ h => ext h)
  exact Fintype.ofFinite _

abbrev Factor (i : Coordinate U) := U ⧸ i.K
abbrev proj (i : Coordinate U) : U →* Factor i := QuotientGroup.mk' i.K

theorem onto (i : Coordinate U) : Function.Surjective i.proj :=
  QuotientGroup.mk'_surjective _

theorem kernel (i : Coordinate U) : i.proj.ker = i.K := QuotientGroup.ker_mk' _

def ofEpi [IsSimpleGroup V] (q : U →* V) (hq : Function.Surjective q)
    (h : Nonabelian V) : Coordinate U where
  K := q.ker
  simple := (QuotientGroup.quotientKerEquivOfSurjective q hq).isSimpleGroup
  nonab := (comm_iso (QuotientGroup.quotientKerEquivOfSurjective q hq)).mpr h

theorem distinct (i j : Coordinate U) (ne : i ≠ j) : ¬ i.proj.ker ≤ j.proj.ker := by
  intro le
  obtain ⟨d,hd⟩ := descend j.proj i.proj i.onto le
  have onto : Function.Surjective d := by
    intro x
    obtain ⟨a,rfl⟩ := j.onto x
    exact ⟨_,hd a⟩
  have hinj : Function.Injective d := (MonoidHom.ker_eq_bot_iff _).mp
    ((inferInstance : d.ker.Normal).eq_bot_or_eq_top.resolve_right (proper_kernel onto))
  apply ne
  apply ext
  refine i.kernel.symm.trans (Eq.trans (b := j.proj.ker) ?_ j.kernel)
  apply le_antisymm le
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply hinj
  rw [hd,map_one]
  exact hg

def evaluate (U : Type u) [Group U] : U →* (∀ i : Coordinate U, i.Factor) where
  toFun x i := i.proj x
  map_one' := funext fun i => map_one i.proj
  map_mul' a b := funext fun i => map_mul i.proj a b

theorem surjective [Finite U] : Function.Surjective (evaluate U) := by
  intro x
  have pairs (i j : Coordinate U) : ∃ g : U, i.proj g = x i ∧ j.proj g = x j := by
    obtain ⟨g,hg⟩ := i.onto (x i)
    by_cases e : i = j
    · subst j
      exact ⟨g,hg,hg⟩
    obtain ⟨k,hk⟩ := (visible j.proj i.proj j.onto i.onto (i.distinct j e)).1
      ((j.proj g)⁻¹*x j)
    change j.proj k.val = _ at hk
    exact ⟨g*k.val,by rw [map_mul,hg,MonoidHom.mem_ker.mp k.property,mul_one],
      by rw [map_mul,hk,mul_inv_cancel_left]⟩
  obtain ⟨g,hg⟩ := (pairs_exact proj onto nonab x).mpr pairs
  exact ⟨g,funext hg⟩

def pull (e : MulAut U) (i : Coordinate U) : Coordinate U :=
  ofEpi (i.proj.comp e.toMonoidHom) (i.onto.comp e.surjective) i.nonab

theorem mem_pull (e : MulAut U) (i : Coordinate U) (x : U) :
    x ∈ (pull e i).K ↔ e x ∈ i.K := by
  rw [← i.kernel]
  rfl

def permute (U : Type u) [Group U] : MulAut U →* Perm (Coordinate U) where
  toFun e := {
    toFun := pull e⁻¹
    invFun := pull e
    left_inv i := by
      apply ext
      ext x
      rw [mem_pull,mem_pull]
      change e.symm (e x) ∈ i.K ↔ _
      rw [e.symm_apply_apply]
    right_inv i := by
      apply ext
      ext x
      rw [mem_pull,mem_pull]
      change e (e.symm x) ∈ i.K ↔ _
      rw [e.apply_symm_apply]
  }
  map_one' := by
    apply Equiv.ext
    intro i
    apply ext
    ext x
    change x ∈ (pull (1 : MulAut U)⁻¹ i).K ↔ x ∈ i.K
    rw [mem_pull,inv_one]
    rfl
  map_mul' e f := by
    apply Equiv.ext
    intro i
    apply ext
    ext x
    change x ∈ (pull (e*f)⁻¹ i).K ↔ x ∈ (pull e⁻¹ (pull f⁻¹ i)).K
    rw [mem_pull,mem_pull,mem_pull,mul_inv_rev,MulAut.mul_apply]

theorem inner_fixed (x : U) : permute U (MulAut.conj x) = 1 := by
  apply Equiv.ext
  intro i
  apply ext
  ext y
  change y ∈ (pull (MulAut.conj x)⁻¹ i).K ↔ y ∈ i.K
  rw [mem_pull,← map_inv,MulAut.conj_apply]
  constructor
  · intro h
    simpa [mul_assoc] using i.normal.conj_mem _ h x
  · intro h
    exact i.normal.conj_mem _ h x⁻¹

end Coordinate
end QIso.Factors

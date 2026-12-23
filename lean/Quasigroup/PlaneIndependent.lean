import Quasigroup.PlaneWeights
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

/-! Distinct simultaneous weights give an internal direct sum on an
abelian group. Remove one index by a separating linear factor. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {D : Type w} {M : Type z} [AddCommGroup M]
    {a : D → End M} {r : K → End M} {v : M}

def space (a : D → End M) (r : K → End M) (c : D → K) : AddSubgroup M where
  carrier := {x | At a r c x}
  zero_mem' i := by simp
  add_mem' {x y} p q i := by rw [map_add,map_add,p i,q i]
  neg_mem' {x} p i := by rw [map_neg,map_neg,p i]

namespace Spectrum
variable (h : Spectrum a r) {c : I → D → K} (inj : Function.Injective c)
include h inj

theorem independent (S : Finset I) (v : I → M) (p : ∀ i, At a r (c i) (v i))
    (z : ∑ i ∈ S, v i = 0) : ∀ i ∈ S, v i = 0 := by
  induction S using Finset.induction_on generalizing v with
  | empty => simp
  | @insert k S out ih =>
    rw [Finset.sum_insert out] at z
    have rest (i : I) (m : i ∈ S) : v i = 0 := by
      have d : c i ≠ c k := fun e => out (inj e ▸ m)
      obtain ⟨j,q⟩ := Function.ne_iff.mp d
      let f := a j-r (c k j)
      have fk : f (v k) = 0 := sub_eq_zero.mpr (p k j)
      have e := congrArg f z
      rw [map_add,fk,zero_add,map_sum,map_zero] at e
      have t := ih (fun l => f (v l)) (fun l u => h.diff (p l u)) e i m
      apply h.apart _ _ q
      change r (c i j) (v i) - r (c k j) (v i) = _
      rw [←p i j,map_zero]
      exact t
    intro i m
    rcases Finset.mem_insert.mp m with rfl|k
    · rwa [Finset.sum_eq_zero rest,add_zero] at z
    exact rest i k

theorem embedding [Fintype I] :
    Function.Injective (fun v : ∀ i, space a r (c i) => ∑ i, (v i).val) := by
  intro x y e
  have p (i : I) : At a r (c i) ((x i).val-(y i).val) :=
    (space a r (c i)).sub_mem (x i).property (y i).property
  have z : ∑ i, ((x i).val-(y i).val) = 0 := by rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr e
  funext i
  exact Subtype.ext (sub_eq_zero.mp
    (h.independent inj Finset.univ _ p z i (Finset.mem_univ _)))

theorem size [Fintype I] [Finite M] {p d : ℕ} (prime : Nat.Prime p) (order : Nat.card M = p^d)
    (live : ∀ i, ∃ v, At a r (c i) v ∧ v ≠ 0) :
    p^Fintype.card I ≤ Nat.card M := by
  have lower (i : I) : p ≤ Nat.card (space a r (c i)) := by
    obtain ⟨v,t,e⟩ := live i
    let U := space a r (c i)
    haveI : Nontrivial U := ⟨⟨⟨v,t⟩,0,fun e' => e (congrArg Subtype.val e')⟩⟩
    have big : 1 < Nat.card U := Finite.one_lt_card
    obtain ⟨k,_,q⟩ := (Nat.dvd_prime_pow prime).mp
      (U.card_addSubgroup_dvd_card.trans (dvd_of_eq order))
    change p ≤ Nat.card U
    rw [q] at big ⊢
    have pos : 1 ≤ k := Nat.pos_of_ne_zero (fun z => by rw [z,pow_zero] at big; omega)
    exact (pow_one p).symm.le.trans (Nat.pow_le_pow_right prime.pos pos)
  have b := Nat.card_le_card_of_injective _ (h.embedding inj)
  rw [Nat.card_pi] at b
  refine le_trans ?_ b
  simpa only [Finset.prod_const,Finset.card_univ] using
    (Finset.prod_le_prod' (s := Finset.univ) (fun i _ => lower i))

end Spectrum
end QIso.Planes

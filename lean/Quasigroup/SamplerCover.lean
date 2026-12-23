import Quasigroup.SamplerSeparate
import Quasigroup.SamplerTree
import Quasigroup.SamplerWide

/-! Cover each coset of index at least 4b by a cell of index at least 4b. Intermediate subgroups need not be enumerated. -/
set_option autoImplicit false
namespace QIso.Sampler
open Finset
universe u v w t
open Fourier Fourier.Greedy Shifts
variable {X : Type u} [AddCommGroup X] [DecidableEq X] {m : ℕ} [NeZero m]
variable [Fintype X] [Module (ZMod m) X] {M : Finset (X → ZMod m)}

omit [DecidableEq X] in
theorem cell_bound {S : Finset X} {U : AddSubgroup X} {a : X}
    (h : ∀ x, x ∈ S ↔ x-a ∈ U) : S.card ≤ Nat.card U := by
  let j : S → U := fun x => ⟨x.val-a,(h x.val).mp x.property⟩
  have hj : Function.Injective j := fun x y e =>
    Subtype.ext (sub_left_inj.mp (congrArg Subtype.val e))
  simpa only [Nat.card_eq_fintype_card (α := ↥S),Fintype.card_coe] using
    Nat.card_le_card_of_injective j hj

theorem descend (full : ∀ f : X →+ ZMod m, ⇑f ∈ M)
    {H U : AddSubgroup X} {S : Finset X} {k b : ℕ} (a : X)
    (smallH : 4*b*Nat.card H ≤ Fintype.card X)
    (sub : H ≤ U) (rep : ∀ x, x ∈ S ↔ x-a ∈ U)
    (fuel : 4*b*Nat.card U < 2^k*Fintype.card X) :
    ∃ T ∈ tree M S k, 4*b*T.card ≤ Fintype.card X ∧ ∀ x, x-a ∈ H → x ∈ T := by
  induction k generalizing U S with
  | zero =>
    rw [pow_zero,one_mul] at fuel
    exact ⟨S,keep _ _ _,(Nat.mul_le_mul_left _ (cell_bound rep)).trans fuel.le,
      fun x e => (rep x).mpr (sub e)⟩
  | succ k ih =>
    by_cases stop : 4*b*Nat.card U ≤ Fintype.card X
    · exact ⟨S,keep _ _ _,(Nat.mul_le_mul_left _ (cell_bound rep)).trans stop,
        fun x e => (rep x).mpr (sub e)⟩
    have lt : H < U := lt_of_le_of_ne sub fun e => stop (e ▸ smallH)
    obtain ⟨f,l,t⟩ := narrow (m := m) lt
    let D := S.filter fun x => f x = f a
    have hr : ∀ x, x ∈ D ↔ x-a ∈ U ⊓ f.ker := by
      intro x
      rw [mem_filter,rep,AddSubgroup.mem_inf,AddMonoidHom.mem_ker,map_sub,sub_eq_zero]
    have p : 4*b*Nat.card ↥(U ⊓ f.ker) < 2^k*Fintype.card X := by
      rw [pow_succ',mul_assoc 2] at fuel
      apply Nat.lt_of_mul_lt_mul_left (a := 2)
      rw [mul_left_comm]
      exact (Nat.mul_le_mul_left _ t).trans_lt fuel
    obtain ⟨T,mem,hT⟩ := ih l hr p
    exact ⟨T,mem_biUnion.mpr ⟨D,one_child _ (full f) S a,mem⟩,hT⟩

theorem cover (b : ℕ) (full : ∀ f : X →+ ZMod m, ⇑f ∈ M) : Covers b (small M b) := by
  intro H a h
  have u : ∀ x, x ∈ (univ : Finset X) ↔ x-a ∈ (⊤ : AddSubgroup X) := by simp
  have v : 4*b * Nat.card ↥(⊤ : AddSubgroup X) < 2^bits (4*b)*Fintype.card X := by
    rw [AddSubgroup.card_top,Nat.card_eq_fintype_card]
    exact Nat.mul_lt_mul_of_pos_right (ceiling _) Fintype.card_pos
  obtain ⟨T,mT,hT,e⟩ := descend full a h le_top u v
  exact ⟨T,mem_filter.mpr ⟨mT,hT⟩,e⟩

end QIso.Sampler


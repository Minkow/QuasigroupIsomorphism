import Mathlib.Algebra.Field.ZMod
import Quasigroup.KernelWords
import Mathlib.LinearAlgebra.Dimension.Free

/-! When every coordinate kernel is invariant, arbitrary coordinate
order suffices. A trivial action is the main application. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.CoordinateFlag
open Module
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {F : Type w} [AddCommGroup F] {ι : Type r} (e : M →+ (ι → F))

def cut (s : Finset ι) : AddSubgroup M where
  carrier := {x | ∀ i ∈ s, e x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i hi
    rw [map_add,Pi.add_apply,ha i hi,hb i hi,add_zero]
  neg_mem' := by
    intro a ha i hi
    rw [map_neg,Pi.neg_apply,ha i hi,neg_zero]

theorem none : cut e ∅ = ⊤ := by
  ext x
  exact iff_of_true (fun _ hi => (Finset.notMem_empty _ hi).elim) (AddSubgroup.mem_top _)

theorem all [Fintype ι] (inj : Function.Injective e) : cut e Finset.univ = ⊥ := by
  ext x
  rw [AddSubgroup.mem_bot]
  refine ⟨fun h => inj ?_,fun h => h.symm ▸ (cut e Finset.univ).zero_mem⟩
  rw [map_zero]
  exact funext fun i => h i (Finset.mem_univ i)

variable [Finite F]
theorem step (s : Finset ι) (i : ι) :
    Bound (cut e (insert i s)) (cut e s) (Nat.card F) := by
  refine encode (fun x => e x i) le_rfl ?_
  intro x hx y hy h j hj
  rw [map_sub,Pi.sub_apply,sub_eq_zero]
  rcases Finset.mem_insert.mp hj with rfl | t
  · exact h
  exact (hx j t).trans (hy j t).symm

theorem stages (stable : ∀ s, InvariantUnder G (cut e s)) (s : Finset ι) :
    Stages G (Nat.card F) (cut e s) ⊤ s.card := by
  induction s using Finset.induction_on with
  | empty => rw [none,Finset.card_empty]; exact .same
  | @insert i s h ih =>
    rw [Finset.card_insert_of_notMem h]
    exact .extend (stable s) (fun _ hx j hj => hx j (Finset.mem_insert_of_mem hj)) (step e s i) ih

theorem trivial (G : Type u) [Group G] [DistribMulAction G M] (fix : ∀ (g : G) (x : M), g • x = x)
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) M] [FiniteDimensional (ZMod p) M] :
    Stages G p (⊥ : AddSubgroup M) ⊤ (finrank (ZMod p) M) := by
  let b := (finBasis (ZMod p) M).equivFun
  have h (s) : InvariantUnder G (cut b.toAddMonoidHom s) := fun g x hx => by
    rw [fix]
    exact hx
  have t := stages b.toAddMonoidHom h Finset.univ
  rw [all b.toAddMonoidHom b.injective,Finset.card_univ,Fintype.card_fin,
    Nat.card_eq_fintype_card,ZMod.card] at t
  exact t

end QIso.Gluing.CoordinateFlag

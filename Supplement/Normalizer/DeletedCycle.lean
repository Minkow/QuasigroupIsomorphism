import Supplement.Normalizer.Implementers
import Supplement.DeletedDifferences

/-!
# Two cyclic vectors for a permutation quotient

The square of a full cycle is even for either parity of the degree.
Its translates of two adjacent coordinate differences include every
edge of the cycle. This works before taking the quotient, including
when the characteristic divides the degree.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Deletion
open Implementer
universe v
variable {G V D I : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  [Fintype I] {F : Aug D I →ₗ[D] V} {ρ : G →* AddAut V}

theorem along_cycle (σ : Equiv.Perm I) (s : σ.IsCycleOn (Finset.univ : Finset I))
    (i : I) (p : I → Prop) (a : p i) (b : p (σ i)) (step : ∀ j, p j → p (σ (σ j))) :
    ∀ j, p j := by
  have t (n : ℕ) : p ((σ^n) i) ∧ p (σ ((σ^n) i)) := by
    induction n with
    | zero => rw [pow_zero]; exact ⟨a,b⟩
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact ⟨ih.2,step _ ih.1⟩
  intro j
  obtain ⟨n,_,rfl⟩ := s.exists_pow_eq (Finset.mem_univ i) (Finset.mem_univ j)
  exact (t n).1

theorem cycle_ext (σ : Equiv.Perm I) (s : σ.IsCycleOn (Finset.univ : Finset I))
    (i : I) {f h : Aug D I →ₗ[D] V}
    (edges : ∀ j, f (diff D (σ j) j) = h (diff D (σ j) j)) : f = h := by
  have step (j : I) : diff D (σ j) i = diff D (σ j) j + diff D j i := by
    apply Subtype.ext
    exact (sub_add_sub_cancel _ _ _).symm
  have p (n : ℕ) : f (diff D ((σ^n) i) i) = h (diff D ((σ^n) i) i) := by
    induction n with
    | zero =>
      rw [pow_zero,Equiv.Perm.one_apply,show diff D i i = 0 from Subtype.ext (sub_self _),
        map_zero,map_zero]
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,step,map_add,map_add,edges,ih]
  apply LinearMap.ext
  intro x
  rw [←expansion i x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨n,_,rfl⟩ := s.exists_pow_eq (Finset.mem_univ i) (Finset.mem_univ j)
  rw [map_smul,map_smul,p]

theorem Model.cyclic (m : Model ρ F) :
    ∃ (a : G) (u w : V), ∀ (f h : V ≃ₗ[D] V) (b : G),
      (∀ x, f (ρ a x) = ρ b (f x)) → (∀ x, h (ρ a x) = ρ b (h x)) →
      f u = h u → f w = h w → f = h := by
  obtain ⟨σ,s,_⟩ := Finset.exists_cycleOn (Finset.univ : Finset I)
  obtain ⟨i,_,_,_⟩ := three m.letters
  obtain ⟨a,t⟩ := m.even (σ*σ) (by rw [Equiv.Perm.sign_mul,Int.units_mul_self])
  let x (j : I) := F (diff D (σ j) j)
  have shift (j : I) : ρ a (x j) = x (σ (σ j)) := by
    unfold x
    rw [←t,permute_diff]
    rfl
  refine ⟨a,x i,x (σ i),fun f h b hf hh l r => ?_⟩
  have e : ∀ j, f (x j) = h (x j) := by
    apply along_cycle σ s i (fun j => f (x j) = h (x j)) l r
    intro j z
    rw [←shift,hf,hh,z]
  have k : f.toLinearMap.comp F = h.toLinearMap.comp F := cycle_ext σ s i e
  apply LinearEquiv.ext
  intro y
  obtain ⟨z,rfl⟩ := m.onto y
  exact DFunLike.congr_fun k z

theorem Model.linear_bound [Finite G] [Finite V] (m : Model ρ F) :
    Nat.card (Implementer.Linear ρ D) ≤ Nat.card V ^ 2 * Nat.card G := by
  obtain ⟨a,u,w,sep⟩ := m.cyclic
  choose τ t using fun f : Implementer.Linear ρ D => f.property
  let label (f : Implementer.Linear ρ D) := ((f.val u,f.val w),τ f a)
  have inj : Function.Injective label := by
    intro f h e
    have z : τ f a = τ h a := congrArg Prod.snd e
    refine Subtype.ext (sep _ _ _ (t f a) ?_ (congrArg (fun r => r.1.1) e)
      (congrArg (fun r => r.1.2) e))
    rw [z]
    exact t h a
  have c := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_prod,Nat.card_prod,←sq] at c

end QIso.Supplement.Deletion

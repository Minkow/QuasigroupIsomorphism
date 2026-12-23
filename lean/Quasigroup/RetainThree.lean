import Quasigroup.DenseRoots
import Quasigroup.TwoRestrictions

/-! Retain compatible subspaces in the three blocks. At most
eight times the rank bound is lost in each block. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallIndex
open BlockTest Module
universe u v w t
variable {K : Type u} [Field K] {E : Fin 3 → Type w}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {G : Type t} [Group G] [DistribMulAction G (Blocks E)] {i j k : Fin 3}
    (R : Roots K E G) (P : Subgroup G)

structure Retained (U W : ∀ i, Submodule K (E i)) (r : ℕ) : Prop where
  split : ∀ i, IsCompl (U i) (W i)
  loss : ∀ i, finrank K (W i) ≤ 8*r
  full : ∀ i k (ik : i ≠ k) (z : E k →ₗ[K] E i), (∀ d, z d ∈ U i) →
    (∀ d ∈ W k, z d = 0) → R.root i k ik z ∈ P

variable [Finite G] [Finite K] [∀ i, FiniteDimensional K (E i)]
    (p : ℕ) [Fact p.Prime] [ch : CharP K p] {r : ℕ}
    (pos : ∀ i, 0 < finrank K (E i))
    (cost : ∀ i, P.index ^ 2 < Nat.card K ^ (finrank K (E i) * (r+1)))
include ch pos cost

theorem retain : ∃ U W, Retained R P U W r := by
  have all (i k : Fin 3) : ∃ B : Submodule K (E i), ∃ L : Submodule K (E k),
      finrank K (E i) ≤ finrank K B + 2*r ∧ finrank K L ≤ 2*r ∧
      ∀ (ik : i ≠ k) (z : E k →ₗ[K] E i), (∀ d, z d ∈ B) →
          (∀ d ∈ L, z d = 0) → R.root i k ik z ∈ P := by
    by_cases ik : i = k
    · exact ⟨⊤,⊥,by simp,by simp,fun h => (h ik).elim⟩
    obtain ⟨j,ij,jk⟩ := third i k
    obtain ⟨B,L,x,y,z⟩ := room R P p ij jk ik (pos j) (cost j)
    exact ⟨B,L,x,y,fun _ => z⟩
  choose B L req using all
  have each (i : Fin 3) : ∃ U W : Submodule K (E i), IsCompl U W ∧ finrank K W ≤ 8*r ∧
      ∀ k, k ≠ i → U ≤ B i k ∧ L k i ≤ W := by
    obtain ⟨a,b,h⟩ := others i
    obtain ⟨U,W,s,into,fix,loss⟩ := two_restrictions (B i a) (B i b) (L a i) (L b i) r
      (req i a).1 (req i b).1 (req a i).2.1 (req b i).2.1
    refine ⟨U,W,s,loss,fun k ki => ?_⟩
    rcases h k ki with rfl|rfl
    · exact ⟨into.trans inf_le_left,le_sup_left.trans fix⟩
    exact ⟨into.trans inf_le_right,le_sup_right.trans fix⟩
  choose U W e using each
  refine ⟨U,W,fun i => (e i).1,fun i => (e i).2.1,?_⟩
  intro i k ik z a b
  exact (req i k).2.2 ik z (fun d => ((e i).2.2 k ik.symm).1 (a d))
    (fun d hd => b d (((e k).2.2 i ik).2 hd))

end QIso.SmallIndex

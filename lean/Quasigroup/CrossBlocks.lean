import Quasigroup.CrossRowPair
import Quasigroup.CrossTwice

/-! A single spare coordinate suffices for arbitrary disjoint
nonidentity blocks. The second endpoint lies inside one of the blocks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

open Matrix BlockTest
variable {N : Type w} [Fintype N] [DecidableEq N] {K : Type*} [Field K]
    {i j k t : N}

local notation "SL" => SpecialLinearGroup N K
variable {o v r : N} {S T : Set N} {g h : SpecialLinearGroup N K}

variable {I : Type*} {s : I → SpecialLinearGroup N K} {B : I → Set N}

structure DisjointTests (s : I → SpecialLinearGroup N K) (B : I → Set N) (o : N) :
    Prop where
  inside : ∀ a, Inside (B a) (s a)
  spare : ∀ a, o ∉ B a
  nontrivial : ∀ a, s a ≠ 1
  apart : ∀ a b, a ≠ b → Disjoint (B a) (B b)

namespace DisjointTests
variable (D : DisjointTests s B o)
include D

theorem pairwise (a b : I) : Commute (s a) (s b) := by
  by_cases e : a = b
  · subst b; exact Commute.refl _
  exact (D.inside a).commute (D.inside b) (D.apart a b e)

theorem first (x : I → N) (m : ∀ a, x a ∈ B a) (e : ∀ a, o ≠ x a) :
    Apart s (fun a => move K (e a) 1) := by
  apply Apart.of_commutes
  · exact fun a b _ => D.pairwise a b
  · intro a b t
    exact ((D.inside b).skip (D.spare b) (Set.disjoint_left.mp (D.apart a b t) (m a))
      (e a)).symm
  intro a b _
  exact commute_moves _ _ (e a).symm (e b).symm _ _

theorem second (x y : I → N) (m : ∀ a, y a ∈ B a)
    (e : ∀ a, o ≠ x a) (f : ∀ a, y a ≠ v) (q : o ≠ v) (z : I → K) :
    Apart (fun a => ⁅s a,move K (e a) 1⁆) (fun a => move K (f a) (z a)) := by
  apply Apart.of_commutes
  · intro a b _
    exact commute_nil
      ((D.inside a).row_disjoint (D.spare a) _ _ _ (D.inside b) (D.spare b))
      ((D.inside b).row_disjoint (D.spare b) _ _ _ (D.inside a) (D.spare a))
  · intro a b n
    have u : y a ∉ B b := Set.disjoint_left.mp (D.apart a b n) (m a)
    apply commute_nil
    · rw [off_move,(D.inside b).read_row (D.spare b),←Matrix.mul_assoc,
        single_mul_single_of_ne _ _ _ _ q.symm,Matrix.zero_mul]
    rw [(D.inside b).read_row (D.spare b),off_move,single_mul_mul_single,
      (D.inside b).inv.avoid_col u,one_mul,zero_mul,single_zero]
  intro a b _
  exact commute_moves _ _ (f b).symm (f a).symm _ _

theorem common (a₀ : I) :
    ∃ v r, ∃ (q : o ≠ v), o ≠ r ∧ r ≠ v ∧ Twice s (move K q 1) := by
  choose x y n using fun a => off_element (s a)⁻¹ (inv_ne_one.mpr (D.nontrivial a))
  have m a := ((D.inside a).inv _ _ (n a)).1
  have h a := ((D.inside a).inv _ _ (n a)).2
  have e (a) : o ≠ x a := fun t => D.spare a (t.symm ▸ m a)
  obtain ⟨v,u,b⟩ := (D.inside a₀).second (D.nontrivial a₀) (y a₀)
  have q : o ≠ v := fun t => D.spare a₀ (t.symm ▸ u)
  have f (a) : y a ≠ v := by
    by_cases p : a = a₀
    · subst a; exact b.symm
    exact fun t => Set.disjoint_left.mp (D.apart a a₀ p) (h a) (t.symm ▸ u)
  let z := fun a => (off (s a)⁻¹ (x a) (y a))⁻¹
  exact ⟨v,y a₀,q,(fun t => D.spare a₀ (t.symm ▸ h a₀)),f a₀,_,_,
    D.first x m e,D.second x y h e f q z,
    fun a => read_single (e a) (f a) q (D.inside a) (D.spare a) (n a)⟩

end DisjointTests

end QIso.Cross

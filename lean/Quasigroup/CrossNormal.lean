import Quasigroup.CrossMatrices

/-! The normal closure of one unit transvection in rank at least
three, by elementary commutators alone. -/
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

variable {H : Subgroup (SpecialLinearGroup N K)} [H.Normal]

theorem full_row (e : i ≠ j) (f : i ≠ k) (s : k ≠ j)
    (m : move K e 1 ∈ H) {r : N} (g : i ≠ r) (c : K) : move K g c ∈ H := by
  have a {r : N} (g : i ≠ r) (t : j ≠ r) (d : K) : move K g d ∈ H := by
    have q := commutator_le_left H ⊤
      (commutator_mem_commutator m (mem_top (move K t d)))
    rwa [across g e t,one_mul] at q
  by_cases b : j = r
  · subst r
    have q := commutator_le_left H ⊤
      (commutator_mem_commutator (a f s.symm 1) (mem_top (move K s c)))
    rwa [across e f s,one_mul] at q
  exact a _ b _

theorem normal_move (e : i ≠ j) (f : i ≠ k) (s : k ≠ j) (m : move K e 1 ∈ H) :
    H = ⊤ := by
  have a {r t : N} (rt : r ≠ t) (it : i ≠ t) (c : K) : move K rt c ∈ H := by
    by_cases b : r = i
    · subst r
      exact full_row e f s m rt c
    have q := commutator_le_right ⊤ H
      (commutator_mem_commutator (mem_top (move K b 1)) (full_row e f s m it c))
    rwa [across rt b it,one_mul] at q
  apply generated
  intro r t rt c
  by_cases b : i = t
  · subst t
    obtain ⟨u,iu,ru⟩ : ∃ u, i ≠ u ∧ r ≠ u := by
      by_cases d : r = j
      · exact ⟨k,f,d.symm ▸ s.symm⟩
      exact ⟨j,e,d⟩
    have q := commutator_le_left H ⊤
      (commutator_mem_commutator (a ru iu c) (mem_top (move K iu.symm 1)))
    rwa [across rt ru iu.symm,mul_one] at q
  exact a _ b _

end QIso.Cross

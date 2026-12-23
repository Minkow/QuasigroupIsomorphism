import Quasigroup.CrossBox
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.FinCases

/-! One of three even permutations on five letters supplies a
bounded block over every field, with order avoiding two specified primes. -/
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

open Equiv
variable {q : ℕ}

structure SmallCycle (q : ℕ) where
  σ : Perm (Fin 5)
  even : Perm.sign σ = 1
  moves : σ 0 ≠ 0
  period : σ^q = 1

def cycle2 : SmallCycle 2 where
  σ := swap 0 1 * swap 2 3
  even := by rw [map_mul,Perm.sign_swap (by decide),Perm.sign_swap (by decide)]; decide
  moves := by decide
  period := by apply Perm.ext; intro i; fin_cases i <;> decide

def cycle3 : SmallCycle 3 where
  σ := swap 0 1 * swap 1 2
  even := by rw [map_mul,Perm.sign_swap (by decide),Perm.sign_swap (by decide)]; decide
  moves := by decide
  period := by apply Perm.ext; intro i; fin_cases i <;> decide

def cycle5 : SmallCycle 5 where
  σ := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4
  even := by
    rw [map_mul,map_mul,map_mul,Perm.sign_swap (by decide),Perm.sign_swap (by decide),
      Perm.sign_swap (by decide),Perm.sign_swap (by decide)]
    decide
  moves := by decide
  period := by apply Perm.ext; intro i; fin_cases i <;> decide

theorem choose_cycle (pp : p.Prime) (pl : l.Prime) :
    ∃ q ≤ 5, q.Prime ∧ p.Coprime q ∧ l.Coprime q ∧ Nonempty (SmallCycle q) := by
  by_cases e : p ≠ 2 ∧ l ≠ 2
  · exact ⟨2,by decide,by decide,(Nat.coprime_primes pp (by decide)).mpr e.1,
      (Nat.coprime_primes pl (by decide)).mpr e.2,⟨cycle2⟩⟩
  by_cases f : p ≠ 3 ∧ l ≠ 3
  · exact ⟨3,by decide,by decide,(Nat.coprime_primes pp (by decide)).mpr f.1,
      (Nat.coprime_primes pl (by decide)).mpr f.2,⟨cycle3⟩⟩
  exact ⟨5,by decide,by decide,(Nat.coprime_primes pp (by decide)).mpr (by omega),
    (Nat.coprime_primes pl (by decide)).mpr (by omega),⟨cycle5⟩⟩

namespace SmallCycle
variable (D : SmallCycle q) (ι : Fin 5 ↪ N)

def perm : Perm N := D.σ.viaEmbedding ι

theorem plus : Perm.sign (D.perm ι) = 1 := by
  rw [perm,Perm.viaEmbedding,Perm.sign_extendDomain,D.even]

omit [Fintype N] [DecidableEq N]

theorem order : D.perm ι ^ q = 1 := by
  change Perm.viaEmbeddingHom ι D.σ ^ q = 1
  rw [←map_pow,D.period,map_one]

theorem nontrivial : D.perm ι (ι 0) ≠ ι 0 := by
  rw [perm,Perm.viaEmbedding_apply]
  exact ι.injective.ne D.moves

theorem fixes (m : i ∉ Set.range ι) : D.perm ι i = i :=
  D.σ.viaEmbedding_apply_of_notMem _ i m

end SmallCycle

end QIso.Cross

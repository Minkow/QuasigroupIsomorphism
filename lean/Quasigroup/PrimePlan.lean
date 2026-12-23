import Quasigroup.PrimarySolver

/-! The same prime-field procedure is available on subgroups of the
original group. Indices and coefficient primes have separate bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Adic
open Short
universe u
variable {G : Type u} [Group G] [Finite G] {I : Type u} [Finite I]
    {a d M p : ℕ}

structure Prepared (σ : G →* Equiv.Perm I) (p a : ℕ) where
  tests : Set (Fin 3 → G)
  valid : ∀ s ∈ tests, Cross.Screen.{u,u} s p a
  solve : PrimeSolver.{u,u,u} σ p tests

def Policy (G : Type u) [Group G] [Finite G] (a d M : ℕ) :=
  ∀ (S : List G) {I : Type u} [Finite I], Nat.card I ≤ M →
    ∀ (σ : groupOf S →* Equiv.Perm I) (p : ℕ) [Fact p.Prime], p ≤ d → Prepared σ p a

def unlimited {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (σ : G →* Equiv.Perm I) (p a : ℕ) [Fact p.Prime] : Prepared σ p a where
  tests := ∅
  valid := by simp
  solve := fromFlags σ ok (full_price σ p ∅)

def fullSearch {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S) : Policy G a d M :=
  fun S _ _ _ σ p _ _ => unlimited (Sims.member_subtype ok (groupOf S)) σ p a

def prepare (pol : Policy G a d M) {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S) (S : List G)
    (small : Nat.card I ≤ M) (σ : groupOf S →* Equiv.Perm I) (p : ℕ)
    [Fact p.Prime] : Prepared σ p a :=
  if le : p ≤ d then pol S small σ p le
  else unlimited (Sims.member_subtype ok (groupOf S)) σ p a

structure PrimePowers {K : Type} (m : K → ℕ) (d : ℕ) where
  p : K → ℕ
  e : K → ℕ
  prime : ∀ k, Fact (p k).Prime
  eqn : ∀ k, m k = p k ^ e k
  bound : ∀ k, m k ≤ d

namespace PrimePowers
variable {K : Type} {m : K → ℕ} (r : PrimePowers m d)

theorem zero (k : K) (h : d < r.p k) : r.e k = 0 := by
  by_contra e
  have b := r.bound k
  rw [r.eqn] at b
  exact h.not_ge ((Nat.le_self_pow e _).trans b)

def f (k : K) : ℤ →+ ZMod (m k) := (Int.castRingHom _).toAddMonoidHom

theorem onto (k : K) : Function.Surjective (f (m := m) k) := ZMod.intCast_surjective

theorem kill (k : K) (x : ZMod (m k)) : r.p k ^ r.e k • x = 0 := by
  rw [←r.eqn,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem sum [Fintype K] : ∑ k, r.e k ≤ Fintype.card K * Nat.log 2 d := by
  have le (k : K) : r.e k ≤ Nat.log 2 d := by
    apply Nat.le_log_of_pow_le (by decide)
    refine (Nat.pow_le_pow_left (r.prime k).out.two_le _).trans ?_
    rw [←r.eqn]
    exact r.bound k
  simpa only [Finset.card_univ,smul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ r.e (Nat.log 2 d) (fun k _ => le k)

end PrimePowers
end QIso.Adic

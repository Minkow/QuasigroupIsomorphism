import Quasigroup.PlanePure

/-! For odd defining characteristic the sign eigenspaces live in
the original abelian p-group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {D : Type w} {M : Type z} [AddCommGroup M]
    {a : D → End M} {r : K → End M} {v : M}

def sign (M : Type z) [AddCommGroup M] (b : Bool) : End M := if b then -1 else 1

theorem signs (c : Nat.Coprime 2 (Nat.card M)) (p : ∀ i, a i*a i = 1)
    (e : ∀ i j, Commute (a i) (a j)) : Spectrum a (sign M) where
  axes := e
  scalars u v := by cases u <;> cases v <;> simp [sign,Commute]
  mixed i v := by cases v <;> simp [sign,Commute]
  apart i j ne := by
    have h (x : M) (k : x = -x) : x = 0 :=
      cancel c (by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp k)
    apply diff_inj
    cases i <;> cases j
    · exact False.elim (ne rfl)
    · exact h
    · exact fun x k => h x k.symm
    exact False.elim (ne rfl)
  split i := by
    refine ⟨[false,true],fun x => ?_⟩
    have t : (a i-sign M true)*(a i-sign M false) = 0 := by
      simp only [sign,if_true,Bool.false_eq_true,if_false,sub_neg_eq_add]
      rw [←(Commute.one_right _).mul_self_sub_mul_self_eq,p,one_mul,sub_self]
    exact congrArg (fun f : End M => f x) t

def Permutes (a : D → End M) : Prop :=
  ∀ σ : Equiv.Perm D, ∃ s : End M, Function.Injective s ∧ ∀ i, a i*s = s*a (σ i)

theorem Permutes.signs (d : Permutes a) : Relabel a (sign M) := by
  intro σ
  obtain ⟨s,h,k⟩ := d σ
  exact ⟨s,h,k,fun i => by cases i <;> simp [Commute,sign]⟩

variable {A : PairIndex I → End M}

theorem odd [Fintype I] [Finite M] {p d : ℕ} (prime : Nat.Prime p) (order : Nat.card M = p^d)
    (away : 2 ≠ p) (e : ∀ i j, Commute (A i) (A j)) (square : ∀ i, A i*A i = 1)
    (perm : Permutes A) (small : Nat.card M < p^(Fintype.card I ^ 2))
    {i j : I} (ne : i ≠ j) :
    (A (false,i)-A (true,i)) * (A (false,j)-A (true,j)) = 0 := by
  have h : Nat.Coprime 2 (Nat.card M) := by
    rw [order]
    exact ((Nat.coprime_primes Nat.prime_two prime).mpr away).pow_right _
  exact mixed_zero (signs h square e) perm.signs prime order small
    (fun i => pure_two h (square _) (square _) (e _ _)) ne

end QIso.Planes

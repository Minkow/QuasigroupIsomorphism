import Quasigroup.CubicFixed

/-! Transfer a word identity from a quotient to its preimage
with normal p-kernel. Induct on the size of the abelian group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type u} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {W : Type u} [Group W] {π : G →* W}

variable {I : Type w} {s : I → G} {t : Fin 3 → G} {ρ : Rep G M} {q d : ℕ}

def Tested (t : I → W) (L : List I) (p b : ℕ) : Prop :=
  ∀ {M : Type u} [AddCommGroup M] [Finite M] {d : ℕ},
    Nat.card M = p^d → d ≤ b → ∀ ρ : Rep W M, word ρ t L = 0

theorem word_equal {σ : Rep W M} {t : I → W} (e : ∀ i, σ (t i) = ρ (s i))
    (L : List I) : word σ t L = word ρ s L := by
  have q : (fun i => act σ (t i)-1) = (fun i => act ρ (s i)-1) := by
    funext i
    exact congrArg (fun u : (End M)ˣ => u.val-1) (e i)
  rw [word,word,q]

variable {L : List I} [Finite M] [Fact p.Prime] (π : G →* W)
    (sur : Function.Surjective π) (pg : IsPGroup p π.ker)
    (comm : ∀ i j, Commute (s i) (s j)) (cop : q.Coprime p) (per : ∀ i, s i^q = 1)
    (test : Tested (π ∘ s) L p b)
include sur pg comm cop per test

theorem lift_word (order : Nat.card M = p^d) (size : d ≤ b) (ρ : Rep G M) :
    word ρ s L = 0 := by
  induction d using Nat.strong_induction_on generalizing M with
  | h d ih =>
    by_cases n : d = 0
    · rw [n,pow_zero] at order
      haveI := (Nat.card_eq_one_iff_unique.mp order).1
      exact AddMonoidHom.ext fun _ => Subsingleton.elim _ _
    obtain ⟨a,c,le,lt,m,k⟩ := fixed_orders ρ pg order (Nat.pos_of_ne_zero n)
    have prime : q.Coprime (Nat.card M) := by rw [order]; exact cop.pow_right _
    apply word_zero comm prime per
    apply square_word (fixed_stable ρ π.ker)
    · obtain ⟨σ,e⟩ := descended π sur _ (fixed_kernel ρ π.ker)
      have eq : word σ (π ∘ s) L = word (onFix ρ π.ker) s L :=
        word_equal (fun i => e (s i)) L
      exact eq.symm.trans (test m (le.trans size) σ)
    exact ih c lt k (lt.le.trans size) (quotientRep (fixed_stable ρ π.ker))

theorem lift_inverse (order : Nat.card M = p^d) (size : d ≤ b) (ρ : Rep G M) :
    word ρ (fun i => (s i)⁻¹) L = 0 := by
  have t := lift_word π sur pg comm cop per test order size ρ
  simpa only [mul_one] using word_inverse (ρ := ρ) comm L 1 (by rw [t,zero_mul])

end QIso.Cross

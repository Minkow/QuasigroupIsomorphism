import Quasigroup.AdicSource
import Quasigroup.AdicFlags

/-! Isolate the flag problem on prime-field sections. The
unconditional full-search instance states its actual, possibly large, bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Adic
open Tensor Gluing
universe u v w r
variable {G : Type u} [Group G] {I : Type w}
    {X : Type v} [AddCommGroup X] {Y : Type r} [AddCommGroup Y]
    {p n e j : ℕ}

variable {R : Type v} [AddCommGroup R]
    (σ : G →* Equiv.Perm I)

def PrimeFlags (p : ℕ) (T : Set (Fin 3 → G)) (n b : ℕ) : Prop :=
  letI := perm σ (ZMod p)
  ∀ {V : Type r} [AddCommGroup V] [DistribMulAction G V] [Finite V],
    Section G (I → ZMod p) V → (∀ s ∈ T, wordAct V s [0,1,2] = 0) →
      Stages G b (⊥ : AddSubgroup V) ⊤ n

theorem full_price [Finite I] (p : ℕ) [Fact p.Prime] (T : Set (Fin 3 → G)) :
    PrimeFlags.{u,w,r} σ p T 1 (p ^ Nat.card I) := by
  letI := perm σ (ZMod p)
  intro V _ _ _ S _
  apply S.small
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := ZMod p),ZMod.card]

variable [DistribMulAction G Y] [Finite Y]
    (S : letI := perm σ R; Section G (I → R) Y)
    (f : ℤ →+ R) (onto : Function.Surjective f)
    (kill : ∀ x : R, p^e • x = 0) {b : ℕ} {T : Set (Fin 3 → G)}

include onto kill S in
theorem assemble (h : PrimeFlags.{u,w,r} σ p T n b)
    (pass : ∀ s ∈ T, wordAct Y s [0,1,2] = 0) :
    Stages G b (⊥ : AddSubgroup Y) ⊤ (e*n) := by
  letI := perm σ R
  letI := perm σ (ZMod p)
  have d (x : I → R) : p^e • x = 0 := funext fun i => kill (x i)
  have each (j : ℕ) (_ : j < e) : Refined S p j n b := by
    letI := layerAct S p j
    exact h (source σ f onto p j S) (fun s m => inherits S p j (pass s m))
  simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul] using
    rebuild S (fun _ => n) d each

end QIso.Adic

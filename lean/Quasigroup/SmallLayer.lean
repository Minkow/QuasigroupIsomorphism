import Quasigroup.DeltaFunctional
import Quasigroup.FlagPlan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Successive small quotients. Tests may be chosen afresh on the
current invariant subgroup at every step. Only stability of the
common zero set on that subgroup is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Moving
open Gluing Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

variable {b : ℕ} {E : AddSubgroup V}

def Layer (G : Type u) [Group G] [DistribMulAction G V] (b : ℕ) (E : AddSubgroup V) :=
  ∃ D : AddSubgroup V, InvariantUnder G D ∧ D < E ∧ Bound D E b

theorem chain {D F : AddSubgroup V} {n k : ℕ}
    (a : Stages G b D E n) (t : Stages G b E F k) : Stages G b D F (k+n) := by
  induction a with
  | same => exact t
  | extend h le bound _ ih => exact .extend h le bound (ih t)

theorem flag [Finite V] (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    (step : ∀ E : AddSubgroup V, InvariantUnder G E → E ≠ ⊥ → Layer G b E) :
    ∃ n ≤ finrank (ZMod p) V, Stages G b (⊥ : AddSubgroup V) ⊤ n := by
  letI : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  suffices h : ∀ k, ∀ E : AddSubgroup V, InvariantUnder G E →
      finrank (ZMod p) (AddSubgroup.toZModSubmodule p E) ≤ k →
      ∃ n ≤ k, Stages G b (⊥ : AddSubgroup V) E n by
    exact h _ _ Patch.first (by rw [map_top,finrank_top])
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro E stable le
    by_cases e : E = ⊥
    · subst E
      exact ⟨0,Nat.zero_le _,.same⟩
    obtain ⟨D,hD,lt,bound⟩ := step E stable e
    have less := Submodule.finrank_lt_finrank_of_lt
      ((AddSubgroup.toZModSubmodule p).strictMono lt)
    obtain ⟨n,hn,s⟩ := ih _ (less.trans_le le) D hD le_rfl
    exact ⟨1+n,by omega,chain s (.extend stable lt.le bound .same)⟩

theorem measure {I : Type i} [Finite I] (f : I → V →ₗ[ZMod p] ZMod p)
    (stable : InvariantUnder G E)
    (proper : ∃ x ∈ E, ∃ i, f i x ≠ 0)
    (keep : ∀ (g : G), ∀ x ∈ E, (∀ i, f i x = 0) → ∀ i, f i (g • x) = 0)
    (cost : p^(Nat.card I) ≤ b) : Layer G b E := by
  let D : AddSubgroup V := {
    carrier := {x | x ∈ E ∧ ∀ i, f i x = 0}
    zero_mem' := ⟨E.zero_mem,fun _ => map_zero _⟩
    add_mem' := fun hx hy => ⟨E.add_mem hx.1 hy.1,
      fun i => by rw [map_add,hx.2 i,hy.2 i,zero_add]⟩
    neg_mem' := fun hx => ⟨E.neg_mem hx.1, fun i => by rw [map_neg,hx.2 i,neg_zero]⟩ }
  refine ⟨D,fun g x hx => ⟨stable g x hx.1,keep _ _ hx.1 hx.2⟩,
    lt_of_le_not_ge (fun _ h => h.1) ?_,?_⟩
  · obtain ⟨x,hx,i,ne⟩ := proper
    exact fun ge => ne ((ge hx).2 i)
  refine encode (fun x i => f i x) ?_ ?_
  · rw [Nat.card_fun,Nat.card_eq_fintype_card (α := ZMod p),ZMod.card]
    exact cost
  intro x hx y hy eq
  exact ⟨E.sub_mem hx hy,fun i => by rw [map_sub,sub_eq_zero]; exact congrFun eq i⟩

theorem scalar (f : V →ₗ[ZMod p] ZMod p) (stable : InvariantUnder G E)
    (proper : ∃ x ∈ E, f x ≠ 0)
    (keep : ∀ g : G, ∀ x ∈ E, f (g • x) = f x)
    (cost : p ≤ b) : Layer G b E := by
  obtain ⟨x,hx,t⟩ := proper
  exact measure (fun _ : Unit => f) stable ⟨x,hx,(),t⟩
    (fun g y hy a _ => (keep g y hy).trans (a ())) (by simpa using cost)

theorem separate [Finite V] (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    {x : V} (h : x ≠ 0) : ∃ f : V →ₗ[ZMod p] ZMod p, f x ≠ 0 := by
  letI : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  let e := (finBasis (ZMod p) V).equivFun
  by_contra! t
  exact h (e.injective (by
    rw [map_zero]
    exact funext fun i => t ((LinearMap.proj i).comp e.toLinearMap)))

end QIso.Moving

import Quasigroup.SingleBatch

/-! One witness per batch over the same base gives a single
permutation passing all singleton tests. The old points agree because
their action was already fixed by the common base map. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Equiv Active Finset
universe u v w t
variable {α G : Type u} [Group G] {P : Table α} {V : Family P}
    {β : Type v} {σ : Type w} {τ : Type t} {arity : σ → ℕ}

namespace Base
variable (U : Base V G)

variable {U} {g : G} {p : V.Names → Perm α} (ok : ∀ i, U.Compatible g (p i))

def patch (ok : ∀ i, U.Compatible g (p i)) : Perm α :=
  assemble (l := V.label) (r := V.label) (U.names.ρ g) (fun i =>
    (p i).subtypeEquiv fun x => by rw [(ok i).move,(U.names.ρ g).injective.eq_iff])

theorem patched (x : α) :
    patch ok x = p (V.label x) x := rfl

theorem patch_ok : U.Compatible g (patch ok) := by
  constructor
  · intro x
    rw [patched,(ok _).move]
  intro x
  rw [patched,(ok _).const]

theorem agreement (i : V.Names) : Set.EqOn (p i) (patch ok) (V.row {i}) := by
  intro x hx
  rcases in_scope.mp hx with h|h
  · let y : Batch V.label V.zero := ⟨x,(V.at_zero _).mpr h⟩
    exact ((ok i).const y).trans ((patch_ok ok).const y).symm
  rw [patched,mem_singleton.mp h]

variable (U) (Q : Table β) (c : Paint α arity τ) (d : Paint β arity τ) (e : α ≃ β)

def comparisons (g : G) (p : Perm α) :=
  U.Compatible g p ∧ ∀ i : V.Names, Test P Q c d (p.trans e) (V.row {i})

theorem independent (g : G) :
    (∃ p, U.comparisons Q c d e g p) ↔
      ∀ i : V.Names, ∃ p, U.Compatible g p ∧ Test P Q c d (p.trans e) (V.row {i}) := by
  constructor
  · exact fun ⟨p,h,t⟩ i => ⟨p,h,t i⟩
  intro h
  choose p comp test using h
  exact ⟨patch comp,patch_ok comp,fun i =>
    (test i).congr (fun _ hx => congrArg e (agreement comp i hx))⟩

end Base
end QIso.Glue.Family

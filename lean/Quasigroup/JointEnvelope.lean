import Quasigroup.JointQuadratic

/-! The group preserving the commuting algebra, all invariant pairings and all invariant quadratic refinements. Over a prime field these conditions are closed under composition and inversion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

namespace Invariants
open commuting

structure Respects (R : Subgroup Q.Marginal) (g : Q.Marginal) : Prop where
  scalar : ∀ a : commuting R, ∀ x, a.val (g.val x) = g.val (a.val x)
  form : ∀ B : LinearMap.BilinForm (ZMod p) Q.X,
    PrimeForm.Fixed R B → ∀ x y, B (g.val x) (g.val y) = B x y
  quadratic : ∀ q : Q.X → ZMod p, Pairing (polar (Q := Q) q) →
    Fixed R q → ∀ x, q (g.val x) = q x

def envelope (R : Subgroup Q.Marginal) : Subgroup Q.Marginal where
  carrier := {g | Respects R g}
  one_mem' := ⟨fun _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  mul_mem' {g h} s t :=
    ⟨fun a x => (s.scalar a _).trans (congrArg g.val (t.scalar a x)),
      fun B f x y => (s.form B f _ _).trans (t.form B f x y),
      fun q b f x => (s.quadratic q b f _).trans (t.quadratic q b f x)⟩
  inv_mem' {g} s := by
    constructor
    · intro a x
      apply g.val.injective
      rw [←s.scalar,back,back]
    · intro B f x y
      simpa only [back] using (s.form B f ((g⁻¹).val x) ((g⁻¹).val y)).symm
    intro q b f x
    simpa only [back] using (s.quadratic q b f ((g⁻¹).val x)).symm

theorem own : R ≤ envelope R := by
  intro g h
  exact ⟨fun a => a.property ⟨g,h⟩,fun _ t => t _ h,fun _ _ t => t _ h⟩

theorem inside (n : R.Normal) (irr : ¬ Reducible (Q.preimage R) p Q.X)
    (big : 1 < Nat.card R) (pos : 0 < Q.a) (perf : Perfect H) :
    H ≤ envelope R := by
  intro g h
  exact ⟨fun a => commuting.linear n g a pos irr perf h,
    fun _ f => PrimeForm.preserves n irr f pos perf g h,
    fun _ b f => quadratic n irr big pos perf f b g h⟩

theorem generated (n : R.Normal) (irr : ¬ Reducible (Q.preimage R) p Q.X)
    (big : 1 < Nat.card R) (pos : 0 < Q.a) (perf : Perfect H)
    (full : ⁅envelope R,envelope R⁆ ≤ R) : H ≤ R :=
  let e := inside n irr big pos perf
  perf.symm.le.trans ((commutator_mono e e).trans full)

end Invariants

end QIso.Tensor.Problem

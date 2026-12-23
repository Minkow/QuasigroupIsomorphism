import Quasigroup.ContraForms
import Quasigroup.RestrictedTail
import Quasigroup.GeneratorEquations

/-! Combine the congruence solver, small-index image restriction,
generator checks for a coboundary and the bounded residual program.
The group on which the last program runs depends on the first
answer and may project to a proper subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Glue Gluing Module Pairing
universe u v w t i j r
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {ι : Type i} {σ : Type j} {δ : Type t} {G : Type w} [Group G]
    {M : Type r} [AddCommGroup M] [DistribMulAction G M]

structure FormReduction (P : Patch G M) (S : List G) (k V ι σ δ : Type*)
    [Field k] [AddCommGroup V] [Module k V] (n b d t : ℕ) where
  frame : Frame k V σ δ
  ρ : G →* (End k V)ˣ
  faithful : Function.Injective ρ
  ambient : ∀ g, ρ g ∈ frame.group
  index : ρ.range.relIndex frame.group ≤ d
  tests : M →+ Forms k V ι
  potential : Forms k V ι
  equations : letI := Frame.act ρ ι
              P.Equations S tests potential
  tail : letI := Frame.act ρ ι
         Tail equations.stable n b t

namespace FormReduction
variable {n b d t : ℕ} {P : Patch G M} {S : List G}
  (D : FormReduction P S k V ι σ δ n b d t) [Finite k] [FiniteDimensional k V]

omit [Finite k] [FiniteDimensional k V] in
theorem stable : InvariantUnder G D.tests.ker :=
  letI := Frame.act D.ρ ι
  D.equations.stable

def quotient (v : M) : (P.bySpace D.stable).Output v := by
  letI := Frame.act D.ρ ι
  exact D.equations.descend v (D.frame.move D.ρ D.faithful D.ambient d D.index
    D.potential (D.potential+D.tests v))

theorem survives (v : M) (g : G) :
    (D.quotient v).val.denotes g ↔ D.tests (P.error g) = D.tests v := by
  have e := (P.bySpace D.stable).answers (w := v) (D.quotient v) g
  change (D.quotient v).val.denotes g ↔ P.error g - v ∈ D.tests.ker at e
  rw [AddMonoidHom.mem_ker,map_sub] at e
  exact e.trans (@sub_eq_zero (Forms k V ι) _ (D.tests (P.error g)) (D.tests v))

variable [Finite G]

def solve (v : M) : P.Solution v := D.tail.finish P v (D.quotient v)

theorem correct (v : M) :
    (∀ g, P.error g = v ↔ (D.solve v).val.denotes g) ∧
    (D.solve v).val.number ≤ Nat.log2 (Nat.card (D.tail.U P)) + (t-1) :=
  ⟨(D.solve v).property,D.tail.finish_bound _ _ _⟩

omit [Finite k] [FiniteDimensional k V] [Finite G] in
theorem costs (v : D.tests.ker) : letI := P.subaction D.stable
    (D.tail.program P v).queries.length ≤ n ∧
    (∀ q ∈ (D.tail.program P v).queries, q.bound = b) ∧
    D.ρ.range.relIndex D.frame.group ≤ d ∧
    D.tail.H.index ≤ t :=
  letI := P.subaction D.stable
  ⟨(D.tail.program P v).length.le.trans D.tail.count,
    (D.tail.program P v).bound,D.index,D.tail.index⟩

end FormReduction
end QIso.Congruence

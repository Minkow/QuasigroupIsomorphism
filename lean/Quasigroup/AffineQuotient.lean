import Quasigroup.DescentCost

/-! Complete the reduction for a kernel acting trivially. The
quotient solver is called only once. Kernel computations use a list
of generators and a membership test for their subgroups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Glue
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {B : Type w} [Group B] (P : Patch G M) {π : G →* B}

open Module Short
theorem quotient_quiet (N : Subgroup G) [N.Normal] (fix : ∀ g ∈ N, ∀ x : M, g • x = x) :
    Quiet (QuotientGroup.mk' N) M := by
  refine ⟨QuotientGroup.mk'_surjective N,?_⟩
  rw [QuotientGroup.ker_mk']
  exact fix


namespace Quiet
variable (q : Quiet π M)
variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) M] (S : List π.ker)
  (gen : Short.groupOf S = ⊤)

variable [FiniteDimensional (ZMod p) M]
  (member : π.ker → List π.ker → Bool)
  (exactTest : ∀ g t, member g t = true ↔ g ∈ groupOf t)

def kernelProgram : (P.on π.ker).Program 0 (finrank (ZMod p) M) p :=
  (P.on π.ker).program 0 (CoordinateFlag.trivial π.ker (fun g => q.fixes _ g.property) p)

theorem kernel_calls :
    (q.kernelProgram P p).queries.length = finrank (ZMod p) M ∧
    ∀ t ∈ (q.kernelProgram P p).queries, t.bound = p :=
  ⟨(q.kernelProgram P p).length,(q.kernelProgram P p).bound⟩

def kernelGenerators : (P.on π.ker).Generators :=
  (P.on π.ker).zeroGenerators ((q.kernelProgram P p).compute member exactTest S gen)

def recover {w : M} (a : (q.reduce P).Output w) : P.Solution w :=
  q.solve P (q.linearSection P p S gen) (q.kernelGenerators P p S gen member exactTest) a

theorem output [Finite G] {w : M} (a : (q.reduce P).Output w) :
    (q.recover P p S gen member exactTest a).val.number ≤
      a.val.number + Nat.log2 (Nat.card π.ker) := by
  unfold recover
  apply (q.solve_size P _ _ _).trans
  apply Nat.add_le_add_left
  rw [kernelGenerators,zero_size]
  exact program_size (P.on π.ker) _ _ _ _ _

def finite [Finite G] {w : M} (a : (q.reduce P).Output w) : P.Solution w :=
  q.recover P p S gen (fun g t => decide (g ∈ groupOf t)) (fun _ _ => decide_eq_true_iff) a

end Quiet
end QIso.Gluing.Patch

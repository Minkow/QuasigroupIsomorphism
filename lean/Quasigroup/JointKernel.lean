import Quasigroup.JointBase

/-! Obtain generators of the translation kernel by sifting on the two
coefficient slots followed by any faithful base of the original action. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

variable {Ω : Type t} [Finite Ω] [MulAction Q.G Ω] (U : List Ω)
  (base : Sims.Base (⊤ : Subgroup Q.G) U) (s : Q.Input)

def lifts : Sims.Lifter Q.G Q.Joint :=
  letI := Q.xAction
  letI := Q.yAction
  Sims.lifter Q.projection Q.pairBase U (p^(Q.a+Q.b) + Nat.card Ω) s.val

include base in
theorem lifts_exact : Sims.Exact (Q.lifts U s) Q.projection s.val := by
  letI := Q.xAction
  letI := Q.yAction
  exact Sims.lifter_exact Q.projection Q.pairBase U (le_of_eq (congrArg (· + Nat.card Ω)
    Q.pair_card)) Q.pairBase_ok base s.val

include base in
theorem lifts_kernel : groupOf (Q.lifts U s).kernel = Q.projection.ker := by
  rw [(Q.lifts_exact U base s).kernel,s.property,top_inf_eq]

def kernelInput : Q.KernelInput :=
  ⟨subgroupList _ _ (Q.lifts_kernel U base s),subgroup_gen _ (Q.lifts_kernel U base s)⟩

theorem kernel_size : (Q.kernelInput U base s).generators.length ≤
    (Q.a+Q.b+U.length)*(p^(Q.a+Q.b)+Nat.card Ω) := by
  letI := Q.xAction
  letI := Q.yAction
  change (subgroupList _ _ (Q.lifts_kernel U base s)).length ≤ _
  rw [subgroup_length]
  have h := Sims.kernel_length Q.projection Q.pairBase U (p^(Q.a+Q.b)+Nat.card Ω) s.val
  rw [Q.pairBase_length] at h
  exact h

end QIso.Tensor.Problem

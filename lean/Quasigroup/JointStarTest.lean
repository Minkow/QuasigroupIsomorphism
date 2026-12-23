import Quasigroup.JointRootQuery
import Quasigroup.NaturalStar

/-! Testing two transvections per coordinate and prime-field basis vector suffices. The same stabilizer table serves all requests. -/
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
variable {K : Type v} [Field K] [Module K Q.X] (e : Over K R)

open Matrix
open scoped Matrix
variable {I : Type v} [Fintype I] [DecidableEq I] (b : Q.X ≃ₗ[K] (I → K))

variable [Module (ZMod p) K] [FiniteDimensional (ZMod p) K]
  (S : Twins.Generators R) (o : I)

def pairs (I K : Type v) [Fintype I] [Field K] (p : ℕ) [Fact p.Prime] [Module (ZMod p) K]
    [FiniteDimensional (ZMod p) K] :=
  (Finset.univ.toList : List I) ×ˢ (linearBase p K)

def starTest : Bool :=
  let f := checkMatrix e b S
  (pairs I K p).all fun z => if z.1 = o then true else
    f (transvection z.1 o z.2) && f (transvection o z.1 z.2)

theorem star_iff : starTest e b S o = true ↔ Twins.Natural.Full (e.matrices b) := by
  rw [starTest,List.all_eq_true]
  constructor
  · intro h
    apply Twins.Natural.from_star (p := p) _ o
    intro i n x hx
    have z := h (i,x) (List.mem_product.mpr
      ⟨Finset.mem_toList.mpr (Finset.mem_univ i),hx⟩)
    dsimp only at z
    rwa [if_neg n,Bool.and_eq_true,matrix_iff,matrix_iff] at z
  intro h z _
  split
  · rfl
  rename_i n
  rw [Bool.and_eq_true,matrix_iff,matrix_iff]
  exact ⟨h _ _ n _,h _ _ (Ne.symm n) _⟩

omit [DecidableEq I] in
include b in
theorem requests : 2*(pairs I K p).length = 2*Q.a := by
  haveI : Finite K := Module.finite_of_finite (ZMod p)
  rw [pairs,List.length_product,linearBase,List.length_map,List.length_finRange,
    Finset.length_toList,Finset.card_univ]
  exact congrArg (2*·) (half_eq b)

end Invariants

end QIso.Tensor.Problem

import Quasigroup.JointRestore
import Quasigroup.SiftProjection

/-! The pair of tensor slots gives a linear base for the faithful
joint image. Its length is the sum of their prime-field dimensions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

def linearBase (p : ℕ) [Fact p.Prime] (X : Type*) [AddCommGroup X] [Module (ZMod p) X]
    [FiniteDimensional (ZMod p) X] : List X :=
  (List.finRange _).map (finBasis (ZMod p) X)

theorem linear_fixes {G X : Type*} [Group G] [AddCommGroup X] [Module (ZMod p) X]
    [FiniteDimensional (ZMod p) X] [DistribMulAction G X] (g : G)
    (h : ∀ z ∈ linearBase p X, g • z = z) (x : X) : g • x = x := by
  have e : operator p X g = LinearMap.id := by
    apply (finBasis (ZMod p) X).ext
    intro i
    exact h _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  exact DFunLike.congr_fun e x

abbrev pairBase := linearBase p (Q.X × Q.Y)

theorem pairBase_length : Q.pairBase.length = Q.a+Q.b := by
  rw [pairBase,linearBase,List.length_map,List.length_finRange,finrank_prod]

theorem pairBase_ok :
    letI := Q.xAction
    letI := Q.yAction
    Sims.Base (⊤ : Subgroup Q.Joint) Q.pairBase := by
  letI := Q.xAction
  letI := Q.yAction
  intro g _ h
  apply Subtype.ext
  apply Prod.ext
  · apply AddEquiv.ext
    intro x
    exact congrArg Prod.fst (linear_fixes g h (x,0))
  apply AddEquiv.ext
  intro y
  exact congrArg Prod.snd (linear_fixes g h (0,y))

theorem pair_card : Nat.card (Q.X × Q.Y) = p^(Q.a+Q.b) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,
    ZMod.card,finrank_prod]

end QIso.Tensor.Problem

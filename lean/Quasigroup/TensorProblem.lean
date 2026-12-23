import Quasigroup.CountedSplit
import Quasigroup.TensorBudget
import Quasigroup.SmallSlot

/-! A tensor equation carries its actual group, two modules, a
subquotient relation, and a cocycle. Changing the first slot and
then exchanging slots covers both kinds of recursive steps. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module Short
attribute [local instance] diagonal
universe u v w
variable {p : ℕ} [Fact p.Prime]

structure Problem (p : ℕ) [Fact p.Prime] where
  G : Type u
  X : Type v
  Y : Type v
  M : Type w
  [group : Group G]
  [finite : Finite G]
  [addX : AddCommGroup X]
  [addY : AddCommGroup Y]
  [addM : AddCommGroup M]
  [vecX : Module (ZMod p) X]
  [vecY : Module (ZMod p) Y]
  [dimX : FiniteDimensional (ZMod p) X]
  [dimY : FiniteDimensional (ZMod p) Y]
  [onX : DistribMulAction G X]
  [onY : DistribMulAction G Y]
  [onM : DistribMulAction G M]
  R : Section G (X ⊗[ZMod p] Y) M
  P : Patch G M

attribute [instance] Problem.group Problem.finite Problem.addX Problem.addY Problem.addM
  Problem.vecX Problem.vecY Problem.dimX Problem.dimY Problem.onX Problem.onY Problem.onM

namespace Problem
variable (Q : Problem.{u,v,w} p)

instance xFinite : Finite Q.X := Module.finite_of_finite (ZMod p)
instance yFinite : Finite Q.Y := Module.finite_of_finite (ZMod p)
instance mFinite : Finite Q.M := by
  letI : Finite (Q.X ⊗[ZMod p] Q.Y) :=
    Finite.of_injective _ (rows p Q.X Q.Y).injective
  exact Finite.of_surjective _ Q.R.surjective

abbrev a := finrank (ZMod p) Q.X
abbrev b := finrank (ZMod p) Q.Y
abbrev rank := Q.a + Q.b
abbrev limit := Budget.nodes p Q.a Q.b
abbrev Input := {S : List Q.G // groupOf S = ⊤}
abbrev Run := ∀ v, Q.P.Counted v Q.limit
abbrev Algorithm := Q.Input → Q.Run

def flip : Problem.{u,v,w} p where
  G := Q.G
  X := Q.Y
  Y := Q.X
  M := Q.M
  R := exchange.trans Q.R
  P := Q.P

theorem flip_rank : Q.flip.rank = Q.rank := Nat.add_comm Q.b Q.a
theorem flip_limit : Q.flip.limit = Q.limit := Budget.exchange _ _ _

def unflip (r : Q.flip.Run) : Q.Run :=
  fun v => (r v).widen Q.flip_limit.le

def small (s : Q.Input) (k : ℕ) (cap : Nat.card (SmallSlot.action Q.G Q.X).range ≤ k) :
    Q.Run := fun v => Q.P.single v (Budget.positive (Fact.out : p.Prime).two_le _ _)
      (SmallSlot.complete Q.R Q.P s.val s.property k cap v)

theorem direct (m : ℕ) (x : Q.a ≤ m) (y : Q.b ≤ m) (run : Q.Run) (v : Q.M) :
    (run v).calls ≤ p^(52*m) ∧
    ∀ g, Q.P.error g = v ↔ (run v).reply.val.denotes g :=
  ⟨(run v).within.trans (Budget.total (Fact.out : p.Prime).two_le x y),(run v).reply.property⟩

end Problem
end QIso.Tensor

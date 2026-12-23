import Quasigroup.JointKernel

/-! A faithful linear action at the root is enough to construct
all the translation-kernel generator lists. No smaller faithful action is
required after taking a subquotient of a slot. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

structure Track (p m : ℕ) (G : Type u) [Group G] where
  Ω : Type t
  [finite : Finite Ω]
  [act : MulAction G Ω]
  U : List Ω
  ok : Sims.Base (⊤ : Subgroup G) U
  points : Nat.card Ω ≤ p^m
  length : U.length ≤ p^m

namespace Track
attribute [instance] finite act
variable {G : Type u} [Group G] (B : Track.{u,t} p m G)

theorem room (p m : ℕ) [Fact p.Prime] : m ≤ p^m :=
  (Nat.lt_two_pow_self (n := m)).le.trans
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)

def down (H : Subgroup G) : Track.{u,t} p m H where
  Ω := B.Ω
  U := B.U
  ok g _ h := Subtype.ext (B.ok g.val trivial h)
  points := B.points
  length := B.length

def linear (p : ℕ) [Fact p.Prime] (G : Type u) [Group G]
    (V : Type t) [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    [DistribMulAction G V] [FaithfulSMul G V] (b : finrank (ZMod p) V ≤ m) :
    Track.{u,t} p m G where
  Ω := V
  finite := Module.finite_of_finite (ZMod p)
  U := linearBase p V
  ok g _ h := FaithfulSMul.eq_of_smul_eq_smul (fun v => (linear_fixes g h v).trans
    (one_smul G v).symm)
  points := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos b
  length := by simpa only [linearBase,List.length_map,List.length_finRange] using b.trans (room p m)
end Track

end QIso.Tensor.Problem

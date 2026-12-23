import Quasigroup.DetectionClosure
import Quasigroup.RestrictedTail

/-! The generator test gives a short flag on the common kernel.
The final adjustment uses one subgroup restriction and no simplicity test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Detection
open Tensor
universe u v w t r i j l
variable {G : Type u} [Group G]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]
    {M : Type t} [AddCommGroup M] [DistribMulAction G M]
    {A : Type r} [AddCommGroup A] {B : Type i} [AddCommGroup B]
local notation "End" => AddMonoid.End

open Gluing Subgroup
variable {D : AddSubgroup M} {S T : Set G} {a b : G}


open Moving Module
variable {p n k cost : ℕ} [Fact p.Prime] [Module (ZMod p) M]

structure Blocks (G : Type u) [Group G] (p cost k : ℕ) [Fact p.Prime] where
  H : Subgroup G
  price : H.index ≤ k
  small : p ≤ cost
  I : Type i
  U : I → Subgroup G
  a : I → G
  cover : H ≤ iSup U
  mark : ∀ i, Marker p H (U i) (a i)
  size : ∀ i, Nat.card (U i) ≤ cost
  left : Set G
  right : Set G
  generate : H ≤ closure left
  express : ∀ i, a i ∈ closure right

namespace Blocks
variable (L : Blocks G p cost k)

def short [Finite M] [Finite G] (stable : InvariantUnder G D)
    (dim : finrank (ZMod p) M ≤ n)
    (zero : ∀ s ∈ L.left, ∀ t ∈ L.right, Silent D s t) : Tail stable n cost k := by
  letI := Section.subAction stable
  letI : FiniteDimensional (ZMod p) M := Module.Finite.of_finite
  letI : Module (ZMod p) D := (D.toZModSubmodule p).module
  have fixed : ∀ i, FixedImage L.H (L.a i) D := by
    intro i g x
    exact Subtype.ext (Silent.both_sets stable zero (L.generate g.property) (L.express i)
      x.val x.property)
  have f := linear_flag L.mark fixed L.cover L.small L.size
  have m : finrank (ZMod p) D ≤ n := (D.toZModSubmodule p).finrank_le.trans dim
  exact ⟨L.H,L.price,f.choose,f.choose_spec.1.trans m,f.choose_spec.2⟩

end Blocks

end QIso.Detection

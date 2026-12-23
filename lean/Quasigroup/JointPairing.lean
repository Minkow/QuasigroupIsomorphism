import Quasigroup.JointBilinear

/-! Using all prime-field coordinates proves preservation of vector-valued biadditive pairings. No symmetry or choice of involution is needed. -/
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
variable {D : Type t} [AddCommGroup D] [Module (ZMod p) D]
  {B : Q.X → Q.X → D} {q : Q.X → D}

structure Pairing (B : Q.X → Q.X → D) : Prop where
  left : ∀ x y z, B (x+y) z = B x z + B y z
  right : ∀ x y z, B x (y+z) = B x y + B x z

def Keeps (R : Subgroup Q.Marginal) (B : Q.X → Q.X → D) :=
  ∀ g ∈ R, ∀ x y, B (g.val x) (g.val y) = B x y

namespace Pairing
variable (A : Pairing (Q := Q) B) (f : Dual (ZMod p) D)

def row (x : Q.X) : Dual (ZMod p) Q.X :=
  (AddMonoidHom.mk' (fun y => f (B x y)) (by
    intro y z
    dsimp only
    rw [A.right,map_add])).toZModLinearMap p

def component : LinearMap.BilinForm (ZMod p) Q.X :=
  (AddMonoidHom.mk' (A.row f) (by
    intro x y
    apply LinearMap.ext
    intro z
    change f (B (x+y) z) = f (B x z) + f (B y z)
    rw [A.left,map_add])).toZModLinearMap p

theorem fixed (u : Keeps R B) : PrimeForm.Fixed R (A.component f) :=
  fun g h x y => congrArg f (u g h x y)

include A in
theorem preserves (n : R.Normal) (irr : ¬ Reducible (Q.preimage R) p Q.X)
    (u : Keeps R B) (pos : 0 < Q.a) (perf : Perfect H) : Keeps H B := by
  intro g hg x y
  apply Module.eval_apply_injective (ZMod p)
  apply LinearMap.ext
  intro z
  exact PrimeForm.preserves n irr (A.fixed z u) pos perf g hg x y

end Pairing
end Invariants

end QIso.Tensor.Problem

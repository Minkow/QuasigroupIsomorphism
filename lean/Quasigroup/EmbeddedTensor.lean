import Quasigroup.MatrixSeries
import Quasigroup.TensorRecursion

/-! Pull the two slots of a tensor back along the very same embedding.
The image section may have been formed after projecting away translations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Gluing.Calls Tensor
universe u v w r t
variable {J : Type w} [Group J] {C : Type w} [Group C]
  {M Y : Type v} [AddCommGroup M] [AddCommGroup Y]
  [DistribMulAction C M] [DistribMulAction J Y]
  {π : J →* C} {D E : AddSubgroup M} {n : ℕ}

namespace Embedded
open scoped TensorProduct
open Module
attribute [local instance] Tensor.diagonal

def down {A : Type v} [AddCommGroup A] [DistribMulAction C A]
    (solve : Embedded C M) (T : Section C M A) : Embedded C A := by
  intro J _ _ x π inj Y _ _ _ R
  letI := DistribMulAction.compHom M π
  letI := DistribMulAction.compHom A π
  exact solve J x π inj Y ((onEmbedding π T).trans R)

variable {p m k : ℕ} [Fact p.Prime] {A B : Type v} [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod p) A] [Module (ZMod p) B] [FiniteDimensional (ZMod p) A]
    [FiniteDimensional (ZMod p) B] [DistribMulAction C A] [DistribMulAction C B]

def tensorProblem [Finite J] (π : J →* C) (R : Within π (A ⊗[ZMod p] B) Y)
    (P : Patch J Y) : Problem.{w,v,v} p := by
  letI := DistribMulAction.compHom A π
  letI := DistribMulAction.compHom B π
  exact {G := J, X := A, Y := B, M := Y, R := R, P := P}

variable (pick : Problem.Choose.{w,v,v} p m k) (finish : Problem.Terminal pick)
    (ha : finrank (ZMod p) A ≤ m) (hb : finrank (ZMod p) B ≤ m)

def tensorRun [Finite J] (x : Input J) (π : J →* C) (R : Within π (A ⊗[ZMod p] B) Y)
    (P : Patch J Y) (w : Y) : P.Counted w (p^(52*m)) :=
  let Q := tensorProblem π R P
  (Problem.recurse pick finish Q ⟨x.gens,x.all⟩ ⟨ha,hb⟩ w).widen
    (Budget.total (Fact.out : p.Prime).two_le ha hb)

def tensor : Embedded C (A ⊗[ZMod p] B) :=
  fun _ _ _ x π _ _ _ _ _ R P w => (tensorRun pick finish ha hb x π R P w).reply

end Embedded

end QIso.Mixed

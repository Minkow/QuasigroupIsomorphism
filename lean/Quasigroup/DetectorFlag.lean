import Quasigroup.DetectorLetters
import Quasigroup.DetectorDepth
import Quasigroup.AxisStepsPrime

/-! A genuine tensor flag on the residual group. Each quotient in the composition series needs just one word. Its two widths are measured over the same prime field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps
universe u v w t i j
variable {H : Type u} [Group H]
    {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {W : Type t} [AddCommGroup W] [DistribMulAction H W]
    {R : Section H V X} {D E : AddSubgroup V} {B : AddSubgroup W}
set_option maxHeartbeats 720000

variable {A : Type i} [AddCommGroup A] [DistribMulAction H A] {p : ℕ} [Fact p.Prime]

attribute [local instance high] both mapsSMul
variable {M : AddSubgroup (A →+ V)} {L : Section H (A →+ V) X}

variable {I : Type j} {N : I → Space.{u,v} p H} {n : ℕ}

open scoped TensorProduct
open Module BlockTest
attribute [local instance] contra diagonal
variable {m : ℕ}
set_option maxHeartbeats 1040000

variable [Finite V] (sz : Fits N m) (two : Bound N 2 (⊤ : AddSubgroup V))
    (C : Chain H (⊤ : AddSubgroup V)) 

def factorWord (r : ℕ) (k : r < C.length) :
    letI := Section.layerAct (C.stable (r+1)) (C.stable r)
    Mixed.Word p m H (Section.Layer (C.F (r+1)) (C.F r)) := by
  letI := Section.layerAct (C.stable (r+1)) (C.stable r)
  exact letter sz (two (C.simple_at r k) ⟨Section.layer _ _,le_top⟩)

def flag : Mixed.TensorFlag p m H V C.length :=
  ⟨C.F,C.stable,C.down,C.top,C.bot,fun r k =>
    letI := Section.layerAct (C.stable (r+1)) (C.stable r)
    one (factorWord sz two C r k)⟩

theorem height (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :
    C.length ≤ finrank (ZMod p) V := by
  letI : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  have h := AxisSteps.layers (p := p) (V := V) (fun x => by
    rw [←Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]) C
  rw [AddSubgroup.card_top,natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod] at h
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp h

end QIso.Detector


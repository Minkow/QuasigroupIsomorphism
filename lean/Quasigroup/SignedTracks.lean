import Quasigroup.SignedAssemble
import Quasigroup.SLGenerate

/-! A Levi element is uniquely specified by its first coordinate and
the invariance of the first summand. No inverse-transpose formula is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

variable {F : Component s I G} {C J B : Set I} {form : Bool}

variable {z v w : V I K}

open Matrix BlockTest
variable {L N : SpecialLinearGroup I K}

structure Tracks (L : SpecialLinearGroup I K) (g : G) : Prop where
  first : ∀ z : V I K, (g • z).1 = L.val *ᵥ z.1
  left : ∀ x : I → K, g • (x,(0 : I → K)) = (L.val *ᵥ x,0)

namespace Tracks
theorem one : Tracks (1 : SpecialLinearGroup I K) (1 : G) := by
  constructor <;> intro z <;> rw [one_smul,SpecialLinearGroup.coe_one,one_mulVec]

theorem mul (a : Tracks L g) (b : Tracks N r) : Tracks (L*N) (g*r) := by
  constructor
  · intro z
    rw [MulAction.mul_smul,a.first,b.first,mulVec_mulVec,SpecialLinearGroup.coe_mul]
  intro x
  rw [MulAction.mul_smul,b.left,a.left,mulVec_mulVec,SpecialLinearGroup.coe_mul]

theorem inv (a : Tracks L g) : Tracks L⁻¹ g⁻¹ := by
  constructor
  · intro z
    have e := a.first (g⁻¹ • z)
    rw [smul_inv_smul] at e
    conv_rhs => rw [e,mulVec_mulVec,←SpecialLinearGroup.coe_mul,inv_mul_cancel,
      SpecialLinearGroup.coe_one,one_mulVec]
  intro x
  rw [inv_smul_eq_iff,a.left,mulVec_mulVec,←SpecialLinearGroup.coe_mul,
    mul_inv_cancel,SpecialLinearGroup.coe_one,one_mulVec]

theorem second (a : Tracks L g) (b : Isometry s I g) (z : V I K) (x : I → K) :
    s.half x (g • z).2 = s.half ((L⁻¹).val *ᵥ x) z.2 := by
  have e := b ((L⁻¹).val *ᵥ x,(0 : I → K)) z
  rw [a.left,mulVec_mulVec,←SpecialLinearGroup.coe_mul,mul_inv_cancel,
    SpecialLinearGroup.coe_one,one_mulVec] at e
  simpa only [Shape.form,Shape.half_zero,mul_zero,sub_zero] using e

theorem unique (a : Tracks L g) (b : Tracks L r) (m : g ∈ F.D) (n : r ∈ F.D) :
    g = r := by
  apply F.same m n
  apply AddMonoidHom.ext
  intro z
  apply Prod.ext
  · exact (a.first z).trans (b.first z).symm
  exact Frame.ext_half (s := s) (fun x =>
    (a.second (F.iso _) z x).trans (b.second (F.iso _) z x).symm)

theorem matrix (a : Tracks L g) (b : Tracks N g) : L = N := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  exact (a.first (Pi.single i 1,0)).symm.trans (b.first _)

end Tracks

end QIso.Signed

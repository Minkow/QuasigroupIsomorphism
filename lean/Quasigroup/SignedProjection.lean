import Quasigroup.SignedMaskInvariant
import Quasigroup.SignedJoinedCut

/-! The chart used by the tests is obtained by projection from a
full signed summand. There is no need to compute a second representation. -/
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

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K]
  {M : Type r} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
attribute [local instance] Tensor.diagonal
local notation "VV" => (V I K ⊗[ZMod p] V I K)

open Congruence
variable {P : Fin 6 ↪ I} {L N : Set (Side × I)}
  {R : Section G (V I K ⊗[ZMod p] V I K) M}
  {H : Subgroup G}
  {W : Type l} [AddCommGroup W] [Module (ZMod p) W]
  {ρ : H →* (Module.End (ZMod p) W)ˣ}

variable {U : Side → Set (Side × I)}

variable {J B C : Set I}

variable {K' : Type t} [Field K'] {I' : Type j} [Fintype I'] [DecidableEq I']
  [DistribMulAction G (V I' K')] {s' : Shape K'} {U' : Side → Set (Side × I')}
  {P' : Fin 6 ↪ I'} {J' B' : Set I'}

variable [Module (ZMod p) K']
  {X : Type i} [AddCommGroup X] [DistribMulAction G X] [Module (ZMod p) X]
  {Y : Type m} [AddCommGroup Y] [DistribMulAction G Y] [Module (ZMod p) Y]

open Gluing Moving Module
variable {F : Component s I G} {form : Bool} {n cost idx : ℕ}
  {F' : Component s' I' G} {form' : Bool} {C' : Set I'} {i' j' : I'}

def action (p : ℕ) (G W : Type*) [Group G] [AddCommGroup W] [Module (ZMod p) W]
    [DistribMulAction G W] : G →* (Module.End (ZMod p) W)ˣ where
  toFun g := ⟨operator p W g,operator p W g⁻¹,LinearMap.ext (smul_inv_smul g),
    LinearMap.ext (inv_smul_smul g)⟩
  map_one' := Units.ext (LinearMap.ext (one_smul G))
  map_mul' g h := Units.ext (LinearMap.ext (mul_smul g h))

def Chart.fromProjection (F : Component s I G) (f : W →+ V I K) (onto : Function.Surjective f)
    (law : ∀ (g : H) x, f ((ρ g).val x) = g.val • f x)
    (fixed : ∀ g : H, OutsideFixed K C g.val) : Chart ρ K (whole C pos) where
  proj := (masked K C).comp f
  onto b := by
    obtain ⟨x,hx⟩ := onto b.val
    refine ⟨x,Subtype.ext ?_⟩
    change mask K C (f x) = b.val
    rw [hx,mask_id]
  law g x := by
    change mask K C (f ((ρ g).val x)) = g.val • mask K C (f x)
    rw [law,(F.iso _).projects (fixed g)]

def Chart.restrict (p : ℕ) [Fact p.Prime] [Module (ZMod p) K]
    (F : Component s I G) (H : Subgroup G) (C : Set I)
    (fixed : ∀ g : H, OutsideFixed K C g.val) :
    Chart (action p H (V I K)) K (whole C pos) :=
  Chart.fromProjection F (AddMonoidHom.id _) Function.surjective_id (fun _ _ => rfl) fixed

end QIso.Signed

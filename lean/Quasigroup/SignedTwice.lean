import Quasigroup.SignedOrdinary

/-! A direct sum with explicit inclusions and projections. Doubling
retains the vanishing data and gives a space for a symmetric pairing. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Gluing Gluing.Patch Tensor Parabolic Ordinary Separation
attribute [local instance] Tensor.diagonal
universe u v w t l r m
variable {A : Type u} [Group A] {B : Type v} [Group B] {G : Type w} [Group G]
  {X : Type t} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type l} [AddCommGroup Y] [DistribMulAction G Y]
  {p : ℕ} [Fact p.Prime]
  {f : A →* G} {k : B →* G}

def leftLeg (G X Y : Type*) [Group G] [AddCommGroup X] [AddCommGroup Y]
    [DistribMulAction G X] [DistribMulAction G Y] : Leg G (X × Y) X :=
  ⟨AddMonoidHom.fst _ _,AddMonoidHom.inl _ _,fun _ _ => rfl,
    fun g _ => Prod.ext rfl (smul_zero g).symm⟩

def rightLeg (G X Y : Type*) [Group G] [AddCommGroup X] [AddCommGroup Y]
    [DistribMulAction G X] [DistribMulAction G Y] : Leg G (X × Y) Y :=
  ⟨AddMonoidHom.snd _ _,AddMonoidHom.inr _ _,fun _ _ => rfl,
    fun g _ => Prod.ext (smul_zero g).symm rfl⟩

theorem leg_pair : (leftLeg G X Y).Covers (rightLeg G X Y) :=
  fun z => Prod.ext (add_zero z.1) (zero_add z.2)

variable [Module (ZMod p) X]

theorem Vanishing.twice (h : Vanishing p G X) : Vanishing p G (X × X) := by
  refine ⟨h.perfect,⟨Leg.combine _ _ leg_pair h.active.h1 h.active.h1,?_⟩,
    Leg.square _ _ leg_pair h.square h.square h.square h.square⟩
  intro z q
  exact Prod.ext (h.active.h0 _ (fun g => congrArg Prod.fst (q g)))
    (h.active.h0 _ (fun g => congrArg Prod.snd (q g)))

end QIso.Signed

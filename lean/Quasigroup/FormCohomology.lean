import Quasigroup.ParaIndexPrime
import Quasigroup.ChangeComposite

/-! Coboundaries for a split form group, with no divisibility hypothesis
on the half-rank or the parabolic index. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w
variable {K : Type u} [Field K] {I : Type v}
  {G : Type w} [Group G] [DistribMulAction G (V I K)] {g h : G} {x y : V I K}

variable [DecidableEq I] [Fintype I] {a i j : I} {s : Shape K}
namespace Frame
variable (B : Frame (I := I) s G)

open Module Parity

open Separation
variable [Finite K] [Finite G] {p : ℕ} [Fact p.Prime] [CharP K p]
  (q : Quadratic (I := I) s G)
  (per : p = 2 → s.Skew → Perfect (⊤ : Subgroup G))

open BlockTest Gluing Gluing.Patch Tensor
open scoped TensorProduct
attribute [local instance] contra Tensor.diagonal
variable [Module (ZMod p) K] (large : 9 ≤ Fintype.card I)

include B q per large in
theorem natural : HOneZero G (V I K) :=
  B.vector_vanish large (B.part_prime q per (by omega))

include B q per large in
theorem ordinary : HOneZero G (V I K ⊗[ZMod p] V I K) :=
  B.square_vanish large (B.part_prime q per (by omega))

def Copy (p : ℕ) (G I K W : Type*) [Group G] [Field K] [AddCommGroup W]
    [DistribMulAction G (V I K)] [DistribMulAction G W] :=
  Nonempty (Change (MulEquiv.refl G) W (V I K)) ∨
  Nonempty (Change (MulEquiv.refl G) W (Covector p (V I K)))

variable {W : Type*} [AddCommGroup W] [DistribMulAction G W]
         {X : Type*} [AddCommGroup X] [DistribMulAction G X]

def orient (T : Copy p G I K W) : Change (MulEquiv.refl G) W (V I K) := by
  let one := SmallIndex.coordinate p K
  exact Classical.choice (T.elim id fun ⟨A⟩ =>
    ⟨A.follow (B.duality one.choose_spec).inverse⟩)

include B q per large

theorem single (T : Copy p G I K W) : HOneZero G W :=
  (B.orient T).pull (B.natural q per large)

theorem tensor [Module (ZMod p) W] [Module (ZMod p) X]
    (T : Copy p G I K W) (U : Copy p G I K X) :
    HOneZero G (W ⊗[ZMod p] X) :=
  ((B.orient T).tensor p (B.orient U)).pull (B.ordinary q per large)

end Frame
end QIso.Parabolic

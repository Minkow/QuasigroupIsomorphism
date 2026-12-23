import Quasigroup.DetectionLift

/-! Postcomposition transports a vanishing cross term into the kernel.
Only the paired operator needs to preserve the section. -/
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

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
attribute [local instance] Tensor.diagonal

local notation "XY" => (End X × End Y)
local notation "Wxy" => (X ⊗[ZMod p] Y)

variable {R : Section G (X ⊗[ZMod p] Y) M} {z : X ⊗[ZMod p] Y}
  {a b c d : End X × End Y}

theorem cross_post (a b : XY) (g : G) :
    acts Wxy g * cross p a b = cross p (both X Y g * a) (both X Y g * b) := by
  apply by_pure
  intro x y
  change g • (cross p a b (x ⊗ₜ[ZMod p] y)) = _
  rw [cross_eval,smul_add,Tensor.pure,Tensor.pure]
  rfl

def Reads (R : Section G (X ⊗[ZMod p] Y) M) (z : Wxy) (a b : XY) :=
  cross p a b z ∈ R.kernel

namespace Reads

theorem add_left (h : Reads R z a b) (k : Reads R z c b) :
    Reads R z (a+c) b := by
  unfold Reads
  rw [map_add,AddMonoidHom.add_apply,AddMonoidHom.add_apply]
  exact R.kernel.add_mem h k

theorem add_right (h : Reads R z a b) (k : Reads R z a d) :
    Reads R z a (b+d) := by
  unfold Reads
  rw [map_add,AddMonoidHom.add_apply]
  exact R.kernel.add_mem h k

theorem move (h : Reads R z a b) (g : G) :
    Reads R z (both X Y g * a) (both X Y g * b) := by
  unfold Reads
  rw [←cross_post]
  exact (Pass.action R g).preserves h

theorem post (h : Reads R z a b) (act : Pass R (cross p c d)) (off : c*b = 0) :
    Reads R z (c*a) (d*b) := by
  have k : (cross p c d * cross p a b) z ∈ R.kernel := act.preserves h
  rw [cross_mul,off,map_zero,AddMonoidHom.zero_apply,add_zero] at k
  exact k

theorem exchange (h : Reads R z a b) : Reads R z b a := by
  have e : cross p b a = cross p a b := add_comm _ _
  rwa [Reads,e]

theorem apply_pair {g f : G} (h : Reads R z a b) {m : M} (rep : R.rel z m)
    (x : win X Y g = a) (y : win X Y f = b) (disj : a*b = 0) :
    g • (f • m-m) - (f • m-m) = 0 := by
  subst a b
  have r := R.sub (R.equiv f rep) rep
  apply R.unique (R.sub (R.equiv g r) r)
  change R.rel ((delta Wxy g * delta Wxy f) z) 0
  rw [double disj]
  exact h

end Reads

end QIso.Detection

import Quasigroup.DetectionSpanning
import Quasigroup.ProbeTarget

/-! An operator with two additive parameters is a source of ordinary
bilinear-form tests, by applying any prime-field functional to its output. -/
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

variable {R : Section G X M} {F : A →+ B →+ End X}

open Congruence
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) M]
  {V : Type j} [AddCommGroup V] [Module (ZMod p) V]
  (q : V →+ A) (r : V →+ B)

variable (L : A →+ B →+ End M) (f : M →ₗ[ZMod p] ZMod p)

def last (m : M) (a : A) : V →ₗ[ZMod p] ZMod p :=
  (AddMonoidHom.mk' (fun y => f (L a (r y) m)) (by
    intro x y
    dsimp only
    rw [map_add,map_add,AddMonoidHom.add_apply,map_add])).toZModLinearMap p

def pair (m : M) : Bil p V :=
  (AddMonoidHom.mk' (fun x => last r L f m (q x)) (by
    intro x y
    apply LinearMap.ext
    intro z
    change f (L (q (x+y)) (r z) m) = f (L (q x) (r z) m) + f (L (q y) (r z) m)
    rw [map_add,map_add,AddMonoidHom.add_apply,AddMonoidHom.add_apply,map_add])).toZModLinearMap p

def probe : M →ₗ[ZMod p] Bil p V :=
  (AddMonoidHom.mk' (pair q r L f) (by
    intro a b
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change f (L (q x) (r y) (a+b)) = f (L (q x) (r y) a) + f (L (q x) (r y) b)
    rw [map_add,map_add])).toZModLinearMap p

theorem probe_apply (m : M) (x y : V) : probe q r L f m x y = f (L (q x) (r y) m) := rfl

end QIso.Detection

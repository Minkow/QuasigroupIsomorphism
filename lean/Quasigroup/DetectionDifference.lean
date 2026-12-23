import Quasigroup.DetectionCross

/-! A double difference on disjoint windows is the full symmetric cross
term. The formula makes sense without any projectors on the quotient. -/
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

def win (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
    [DistribMulAction G X] [DistribMulAction G Y] (g : G) := both X Y g - 1

def delta (X : Type*) [AddCommGroup X] [DistribMulAction G X] (g : G) := acts X g - 1

theorem delta_apply (g : G) (x : X) : delta X g x = g • x - x := rfl

theorem Pass.diff (R : Section G X M) (g : G) : Pass R (delta X g) :=
  (Pass.action R _).sub (Pass.one R)

theorem square_term (g : G) :
    acts Wxy g = box p (both X Y g).1 (both X Y g).2 := by
  apply by_pure
  exact fun x y => Tensor.pure g x y

theorem double {s t : G} (disj : win X Y s * win X Y t = 0) :
    delta Wxy s * delta Wxy t = cross p (win X Y s) (win X Y t) := by
  have prod : both X Y (s*t) = 1 + win X Y s + win X Y t := by
    have u (g : G) : both X Y g = 1 + win X Y g := (add_sub_cancel _ _).symm
    rw [map_mul,u s,u t,add_mul,one_mul,mul_add,disj,add_zero,mul_one,add_right_comm]
  rw [delta,delta,sub_mul,mul_sub,one_mul,mul_one,←map_mul,
    square_term,square_term,square_term,prod]
  have u (g : G) : both X Y g = 1 + win X Y g := (add_sub_cancel _ _).symm
  rw [u s,u t]
  have unit : (1 : End Wxy) = box p (1 : End X) (1 : End Y) :=
    by apply by_pure; intro x y; rfl
  rw [unit]
  change _ = box p (win X Y s).1 (win X Y t).2 + box p (win X Y t).1 (win X Y s).2
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_one,Prod.snd_one,map_add,
    AddMonoidHom.add_apply]
  abel

theorem Pass.double (R : Section G Wxy M) {s t : G}
    (disj : win X Y s * win X Y t = 0) :
    Pass R (cross p (win X Y s) (win X Y t)) := by
  rw [←Detection.double disj]
  exact (Pass.diff R s).mul (Pass.diff R t)

end QIso.Detection

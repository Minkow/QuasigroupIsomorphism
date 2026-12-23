import Quasigroup.DetectionBridge
import Quasigroup.DetectionClosure

/-! The crossed readings obtained from all probes form a biadditive
relation on pairs of endomorphisms, stable under postcomposition. -/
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

variable {D : AddSubgroup M}
def Captured (R : Section G (X ⊗[ZMod p] Y) M) (D : AddSubgroup M) (a b : XY) :=
  ∀ m : M, m ∈ D → ∀ z : Wxy, R.rel z m → Reads R z a b

namespace Captured

theorem add₁ (h : Captured R D a b) (k : Captured R D c b) : Captured R D (a+c) b :=
  fun _ i _ j => (h _ i _ j).add_left (k _ i _ j)

theorem add₂ (h : Captured R D a b) (k : Captured R D a d) : Captured R D a (b+d) :=
  fun _ i _ j => (h _ i _ j).add_right (k _ i _ j)

theorem flip (h : Captured R D a b) : Captured R D b a :=
  fun _ i _ j => (h _ i _ j).exchange

theorem post (h : Captured R D a b) (act : Pass R (cross p c d)) (off : c*b = 0) :
    Captured R D (c*a) (d*b) :=
  fun _ i _ j => (h _ i _ j).post act off

theorem move (h : Captured R D a b) (g : G) :
    Captured R D (both X Y g * a) (both X Y g * b) :=
  fun _ i _ j => (h _ i _ j).move g

theorem silence {g f : G} (h : Captured R D (win X Y g) (win X Y f))
    (disj : win X Y g * win X Y f = 0) : Silent D g f := by
  intro m hm
  obtain ⟨z,rep⟩ := R.onto m
  exact sub_eq_zero.mp ((h _ hm _ rep).apply_pair rep rfl rfl disj)

theorem zero₁ (b : XY) : Captured R D 0 b := by
  intro _ _ _ _
  simp only [Reads,map_zero,AddMonoidHom.zero_apply]
  exact R.kernel.zero_mem

theorem zero₂ (a : XY) : Captured R D a 0 := (zero₁ a).flip

end Captured

end QIso.Detection

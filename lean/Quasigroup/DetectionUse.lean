import Quasigroup.DetectionCaptured
import Quasigroup.DetectionTail
import Quasigroup.ProbeReduction

/-! From ordinary probes to a tail for the actual restricted subgroup.
The original group supplies the lifting motions. They may move discarded slots. -/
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

variable (R : Section G (X ⊗[ZMod p] Y) M) (D : Slides A B (End X × End Y))
  (s t : G)

open Congruence
variable [Module (ZMod p) M]
  {V : Type j} [AddCommGroup V] [Module (ZMod p) V]
  (q : V →+ A) (r : V →+ B)
  {H : Subgroup G} (ρ : H →* (Module.End (ZMod p) V)ˣ)

open Gluing Module
variable {R D s t q r ρ}

theorem Ready.capture (h : Ready R D s t q r ρ) {a : A} {b : B}
    (empty : D.h a b = 0) : Captured R (blind ρ M) (D.d a) (D.e b) :=
  fun _ i _ j => h.separate i j empty

def detected [Finite G] [Finite M] {cost k n : ℕ} (L : Blocks H p cost k)
    (bound : finrank (ZMod p) M ≤ n)
    (pairs : ∀ g ∈ L.left, ∀ f ∈ L.right,
      win X Y g.val * win X Y f.val = 0 ∧
      Captured R (blind ρ M) (win X Y g.val) (win X Y f.val)) :
    Tail (blind_stable ρ M) n cost k :=
  L.short (blind_stable ρ M) bound (fun g a f b =>
    (pairs g a f b).2.silence (pairs g a f b).1)


end QIso.Detection

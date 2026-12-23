import Quasigroup.DetectionVisible
import Quasigroup.DetectionUse

/-! The independent-factor case reduces to four possible placements.
Two movements on the same side have no tensor cross term. -/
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

variable {R : Section G (X ⊗[ZMod p] Y) M}

open Congruence
variable [Module (ZMod p) M] {H : Subgroup G}
    {V : Type j} [AddCommGroup V] [Module (ZMod p) V]
    {ρ : H →* (Module.End (ZMod p) V)ˣ}

inductive SidePair (ρ : H →* (Module.End (ZMod p) V)ˣ) : XY → Prop
  | left {a : End X} : Seen ρ Y a → SidePair ρ (a,0)
  | right {b : End Y} : Seen ρ X b → SidePair ρ (0,b)

omit [Module (ZMod p) M] in
theorem invisible {a b : XY} (e : cross p a b = 0) (D : AddSubgroup M) :
    Captured R D a b := by
  intro m h z r
  unfold Reads
  rw [e]
  exact R.kernel.zero_mem

theorem SidePair.both_sides (R : Section G (X ⊗[ZMod p] Y) M) {a b : XY}
    (u : SidePair ρ a) (v : SidePair ρ b) : Captured R (blind ρ M) a b := by
  cases u with
  | @left a ha =>
    cases v with
    | @left b hb =>
      apply invisible
      change box p a (0 : End Y) + box p b 0 = 0
      rw [map_zero,map_zero,zero_add]
    | right hb => exact ha.pair R hb
  | @right a ha =>
    cases v with
    | left hb => exact (hb.pair R ha).flip
    | @right b hb =>
      apply invisible
      change box p (0 : End X) b + box p 0 a = 0
      simp only [map_zero,AddMonoidHom.zero_apply,zero_add]

def independentTail [Finite G] [Finite M] (R : Section G (X ⊗[ZMod p] Y) M)
    {cost k n : ℕ} (L : Blocks H p cost k) (bound : Module.finrank (ZMod p) M ≤ n)
    (first : ∀ g ∈ L.left, SidePair ρ (win X Y g.val))
    (second : ∀ g ∈ L.right, SidePair ρ (win X Y g.val))
    (disj : ∀ g ∈ L.left, ∀ f ∈ L.right, win X Y g.val * win X Y f.val = 0) :
    Gluing.Tail (blind_stable ρ M) n cost k :=
  detected (R := R) L bound (fun g a f b =>
    ⟨disj g a f b,(first g a).both_sides R (second f b)⟩)


end QIso.Detection

import Quasigroup.DetectionLift
import Quasigroup.DetectionKernel

/-! An equivariant family of descended readings separates the images
of every pair of noninteracting parameters. -/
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

def Compatible :=
  ∀ (g : H) x y, D.Covariant (both X Y g.val) (q x) (q ((ρ g).val x))
    (r y) (r ((ρ g).val y)) (both X Y s) (both X Y t)

theorem invariance (k : Compatible D s t q r ρ) :
    Invariant q r ρ (testPair (p := p) D s t) := by
  intro g x y z
  exact DFunLike.congr_fun (D.invariant (cross p) (k g x y) (pre_act g.val)) z

structure Ready : Prop where
  onto₁ : Function.Surjective q
  onto₂ : Function.Surjective r
  start : Pass R (cross p D.i D.j)
  compat : Compatible D s t q r ρ
  lift : ∃ S T, AddSubgroup.closure S = ⊤ ∧ AddSubgroup.closure T = ⊤ ∧ Lifts D s t S T

variable {R D s t q r ρ} (h : Ready R D s t q r ρ)
include h

theorem Ready.reads {m : M} (k : m ∈ blind ρ M) {z : Wxy} (rep : R.rel z m)
    (a : A) (b : B) : testPair D s t a b z ∈ R.kernel := by
  obtain ⟨S,T,sa,sb,l⟩ := h.lift
  exact detects q r ρ (passes R D s t sa sb h.start l) (invariance D s t q r ρ h.compat)
    h.onto₁ h.onto₂ k rep a b

theorem Ready.separate {m : M} (k : m ∈ blind ρ M) {z : Wxy} (rep : R.rel z m)
    {a : A} {b : B} (disj : D.h a b = 0) :
    cross p (D.d a) (D.e b) z ∈ R.kernel := by
  rw [←D.simple (cross p) (both X Y s) (both X Y t) disj]
  exact h.reads k rep a b


end QIso.Detection

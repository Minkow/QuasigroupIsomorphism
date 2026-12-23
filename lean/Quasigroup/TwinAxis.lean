import Quasigroup.TwinExact
import Quasigroup.SignedDisplayQuotient

/-! A single group in signed coordinates. A slot is represented by
an additive map surjective and equivariant modulo fixed coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving Signed Parabolic Parabolic.Side Detection Tensor
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {p : ℕ} [Fact p.Prime] {m n L k : ℕ}
  {X : Type t} [AddCommGroup X] [Module (ZMod p) X]
  {Y : Type j} [AddCommGroup Y] [Module (ZMod p) Y]


set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 620000

structure Axis (p : ℕ) [Fact p.Prime] (A : Type v) [Group A] (m : ℕ) where
  I : Type i
  K : Type i
  [fin : Fintype I]
  [dec : DecidableEq I]
  [field : Field K]
  [small : Finite K]
  [modp : Module (ZMod p) K]
  [char : CharP K p]
  [action : DistribMulAction A (V I K)]
  shape : Shape K
  form : Bool
  faithful : Distinguishes (⊤ : Subgroup A) (V I K)
  iso : ∀ g : A, Isometry shape I g
  roots : HasRoots (⟨⊤,inferInstance,faithful,iso⟩ : Component shape I A) form Set.univ
  half : form = false → ∀ g : A, ∀ d, Preserves K I d g
  size : 15 ≤ Fintype.card I
  bound : halfRank p I K ≤ m

attribute [instance] Axis.fin Axis.dec Axis.field Axis.small Axis.modp Axis.char

abbrev Axis.space (C : Axis p A m) := V C.I C.K

structure Slot (C : Axis p A m) (ρ : A →* AddAut X) where
  E : Submodule (ZMod p) X
  fixed : ∀ a x, x ∈ E → ρ a x = x
  fn : C.space →+ X
  cover : ∀ x, ∃ z, E.mkQ (fn z) = E.mkQ x
  law : ∀ (a : A) (z : C.space), E.mkQ (fn (C.action.smul a z)) = E.mkQ (ρ a (fn z))

structure ComponentMap (f : G →* A) where
  D : Subgroup G
  normal : D.Normal
  faithful : ∀ g ∈ D, f g = 1 → g = 1
  onto : ∀ a, ∃ g ∈ D, f g = a

def ComponentMap.whole (f : G →* A) (h : Function.Bijective f) : ComponentMap f :=
  ⟨⊤,inferInstance,fun _ _ e => h.1 (e.trans (map_one f).symm),by
    intro a
    obtain ⟨g,rfl⟩ := h.2 a
    exact ⟨g,trivial,rfl⟩⟩

end QIso.Twins

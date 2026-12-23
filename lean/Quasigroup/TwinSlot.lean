import Quasigroup.TwinPull

/-! An equivariant slot modulo its fixed coordinates stays valid on
any group whose action factors through the given representation. -/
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
variable {C : Axis.{v,i} p A m} {D : Axis.{w,i} p B m} {f : G →* A} {g : G →* B}
  {ρ : A →* AddAut X} {σ : B →* AddAut Y}

variable [DistribMulAction G X] [DistribMulAction G Y]

def Through (f : G →* A) (ρ : A →* AddAut X) : Prop :=
  ∀ (g : G) x, g • x = ρ (f g) x

namespace Slot
variable (U : Slot C ρ) (act : Through f ρ)

def fixedPart : FixedPart p G X where
  E := U.E
  fix g x h := (act g x).trans (U.fixed _ _ h)

def onto :
    letI : DistribMulAction G (V C.I C.K) := C.pull f
    letI := above (U.fixedPart act).E (U.fixedPart act).stable
    Onto G (V C.I C.K) (X ⧸ (U.fixedPart act).E) := by
  letI : DistribMulAction G (V C.I C.K) := C.pull f
  letI := above (U.fixedPart act).E (U.fixedPart act).stable
  refine ⟨((U.fixedPart act).E.mkQ.toAddMonoidHom).comp U.fn,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := (U.fixedPart act).E.mkQ_surjective z
    exact U.cover x
  intro g z
  apply (U.law (f g) z).trans
  rw [← act g]
  exact upper_eq _ _ g (U.fn z)
end Slot

end QIso.Twins

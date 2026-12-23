import Quasigroup.TwinCoreAction
import Quasigroup.TwinLinkTest

/-! A natural match or a dual match between the two faithful representations suffices for the computed transport. -/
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

variable {q : ℕ} {ρ : A →* AddAut X} {σ : B →* AddAut Y}

namespace Profile
variable (F : Profile.{v,t,i} p ρ m q k) (H : Profile.{w,j,i} p σ m q k)
  [Finite G] [Finite A] [Finite B] (T : Pair G A B)

  (bad : ¬ (F.pair H T).Full)

variable {J : Type t} [Group J] (C : (F.pair H T).Core J)
  (left : Function.Injective ρ) (right : Function.Injective σ)

abbrev acts := ρ.comp F.R.subtype

def HasDual :=
  Nonempty (Slot F.data (dualAction p (F.acts.comp F.U.subtype)))

omit [Finite A] in
theorem faithful (m : Function.Injective ρ) : Function.Injective F.acts :=
  m.comp F.R.subtype_injective

include left right

theorem equivalent (e : X ≃+ Y) (law : ∀ g x, e (F.acts (C.X g) x) = H.acts (C.Y g) (e x)) :
    Nonempty (F.Chosen H T bad) := by
  obtain ⟨u,h,d⟩ := C.descent _ _ (F.faithful left) (H.faithful right) e law F.quasi H.quasi bad
  exact ⟨⟨u,h,F.slot.transport e (fun g x => d g.val x)⟩⟩

theorem dual (v : F.HasDual) (e : BlockTest.Covector p X ≃+ Y)
    (law : ∀ g x, e (dualAction p F.acts (C.X g) x) = H.acts (C.Y g) (e x)) :
    Nonempty (F.Chosen H T bad) := by
  obtain ⟨u,h,d⟩ := C.descent _ _ (dual_injective p _ (F.faithful left)) (H.faithful right)
    e law F.quasi H.quasi bad
  obtain ⟨s⟩ := v
  exact ⟨⟨u,h,s.transport e (fun g x => d g.val x)⟩⟩

end Profile

end QIso.Twins

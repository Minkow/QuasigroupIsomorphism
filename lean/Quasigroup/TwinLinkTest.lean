import Quasigroup.TwinLiftTest
import Quasigroup.TwinSlotSearch
import Quasigroup.TwinProfile

/-! Test whether the actual simple quotient isomorphism admits a compatible transport. Uniqueness of its lift prevents an arbitrary lift from discarding a compatible solution. -/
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

abbrev Chosen := F.Transport H ((F.pair H T).graph F.quasi H.quasi bad)

structure LinkTest where
  test : Bool
  valid : test = true ↔ Nonempty (F.Chosen H T bad)
  result : test = true → F.Chosen H T bad

variable {J : Type t} [Group J]
  (C : (F.pair H T).Core J) {s : Mixed.Input J} (D : Mixed.Projection s C.X)
  (E : Mixed.Projection s C.Y) [Finite Y]

def probe : F.LinkTest H T bad := by
  by_cases h : C.free D E = true
  · let w := C.restore F.quasi H.quasi bad D E h
    let z := Slots.scan F.data
      (σ.comp (H.R.subtype.comp (w.val.toMonoidHom.comp F.U.subtype))) F.gen
    let r := fun a : z.test = true => (⟨w.val,w.property,z.recover a⟩ : F.Chosen H T bad)
    refine ⟨z.test,⟨fun a => ⟨r a⟩,?_⟩,r⟩
    rintro ⟨⟨e,t,l⟩⟩
    have u := C.unique F.quasi H.quasi bad t w.property
    subst e
    exact z.correct.mpr ⟨l⟩
  refine ⟨false,⟨fun n => by contradiction,?_⟩,fun n => by contradiction⟩
  rintro ⟨w⟩
  exact h.elim ((C.free_iff F.quasi H.quasi bad D E).mpr ⟨⟨w.e,w.lifts⟩⟩)

end Profile

end QIso.Twins

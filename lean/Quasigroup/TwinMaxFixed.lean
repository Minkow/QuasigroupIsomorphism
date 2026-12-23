import Quasigroup.TwinSlot
import Quasigroup.TwinList
import Quasigroup.SignedCyclic

/-! Compute fixed coordinates by testing only input generators. Any older slot gives a surjection modulo the largest pointwise fixed space. -/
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

open CyclicScan
namespace Slots
variable (C : Axis.{v,i} p A m) (ρ : A →* AddAut X) (U : Generators A)

def fixed (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] : Submodule (ZMod p) X :=
  ({ carrier := {x | ∀ g ∈ U.list, ρ g x = x}
     zero_mem' := fun _ _ => map_zero _
     add_mem' := fun {x y} h k g m => by rw [map_add,h g m,k g m]
     neg_mem' := fun {x} h g m => by rw [map_neg,h g m] } : AddSubgroup X).toZModSubmodule p

theorem fixed_all (x : X) : x ∈ fixed ρ U p ↔ ∀ g, ρ g x = x := by
  letI : DistribMulAction A X := DistribMulAction.compHom _ ρ
  refine ⟨fun m => ?_,fun m g _ => m g⟩
  have h : Short.groupOf U.list ≤ MulAction.stabilizer A x :=
    (closure_le _).mpr (fun g a => m g a)
  exact fun g => h (by rw [U.generate]; trivial)

def part (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] :
    letI : DistribMulAction A X := DistribMulAction.compHom _ ρ
    FixedPart p A X :=
  letI : DistribMulAction A X := DistribMulAction.compHom _ ρ
  ⟨fixed ρ U p,fun g x a => (fixed_all ρ U x).mp a g⟩

theorem monotone (s : Slot C ρ) : s.E ≤ fixed ρ U p :=
  fun x a => (fixed_all ρ U x).mpr fun g => s.fixed g _ a

theorem weaken (s : Slot C ρ) (x y : X) (e : s.E.mkQ x = s.E.mkQ y) :
    (fixed ρ U p).mkQ x = (fixed ρ U p).mkQ y :=
  (Submodule.Quotient.eq _).mpr (monotone C ρ U s ((Submodule.Quotient.eq _).mp e))

abbrev MaxImage :=
  letI := C.action
  letI : DistribMulAction A X := DistribMulAction.compHom _ ρ
  letI := above (fixed ρ U p) (part ρ U p).stable
  Onto A (V C.I C.K) (X ⧸ fixed ρ U p)

def descend (s : Slot C ρ) : MaxImage C ρ U := by
  letI := C.action
  letI : DistribMulAction A X := DistribMulAction.compHom _ ρ
  letI := above (fixed ρ U p) (part ρ U p).stable
  refine ⟨(fixed ρ U p).mkQ.toAddMonoidHom.comp s.fn,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := (fixed ρ U p).mkQ_surjective y
    obtain ⟨z,h⟩ := s.cover x
    exact ⟨z,weaken C ρ U s _ _ h⟩
  intro g z
  exact (weaken C ρ U s _ _ (s.law g z)).trans (upper_eq _ (part ρ U p).stable g (s.fn z))

end Slots

end QIso.Twins

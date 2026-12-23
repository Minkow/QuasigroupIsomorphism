import Quasigroup.TwinLiftSlot

/-! Decide whether any slot exists and return one if so. The action on the target may be arbitrary, with fixed coordinates of any dimension. -/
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

variable [Finite X]

structure Scan where
  test : Bool
  correct : test = true ↔ Nonempty (Slot C ρ)
  recover : test = true → Slot C ρ

def scan : Scan C ρ := by
  letI := C.action
  letI : DistribMulAction A X := DistribMulAction.compHom _ ρ
  letI := above (fixed ρ U p) (part ρ U p).stable
  letI : Fintype C.K := Fintype.ofFinite _
  letI : Finite (X ⧸ fixed ρ U p) := Finite.of_surjective _ (fixed ρ U p).mkQ_surjective
  letI : Fintype (X ⧸ fixed ρ U p) := Fintype.ofFinite _
  let L := (Finset.univ : Finset (X ⧸ fixed ρ U p)).toList
  have a := generates C
  have q := seek_iff U.list (origin C) U.generate a L (fun y =>
    Finset.mem_toList.mpr (Finset.mem_univ y))
  let test := (seek U.list (origin C) L).isSome
  let restore := fun h : test = true => lift C ρ U
    ⟨recovered U.list (origin C) U.generate a L h,
     recovered_onto U.list (origin C) U.generate a L h,
     recovered_law U.list (origin C) U.generate a L h⟩
  refine ⟨test,⟨fun h => ⟨restore h⟩,?_⟩,restore⟩
  rintro ⟨s⟩
  let d := descend C ρ U s
  exact q.mpr ⟨d.fn,d.law,d.onto⟩

def find (a : Nonempty (Slot C ρ)) : Slot C ρ :=
  let D := scan C ρ U
  D.recover (D.correct.mpr a)

theorem sizes (small : Nat.card X ≤ p^m) : Nat.card (X ⧸ fixed ρ U p) ≤ p^m ∧
    Nat.card (C.space × (X ⧸ fixed ρ U p)) ≤ p^(3*m) := by
  have r := (Nat.card_le_card_of_surjective _ (fixed ρ U p).mkQ_surjective).trans small
  refine ⟨r,?_⟩
  change Nat.card (V C.I C.K × _) ≤ _
  rw [Nat.card_prod,signed_card (p := p),show 3*m = 2*m + m by omega,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_left _ C.bound)) r

end Slots

end QIso.Twins

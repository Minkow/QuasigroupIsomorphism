import Quasigroup.MatrixCostWord

/-! The mixed solver asks for a matrix solution on an arbitrary section. Projection to the image consumes one flag traversal. The prescribed kernel correction is then applied to that same answer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixCost
open Short Schreier Glue Gluing Gluing.Calls Tensor Mixed CallCost
attribute [local instance] Tensor.diagonal
universe u v w r t
variable {J : Type w} [Group J] {C : Type w} [Group C]
  {M Y : Type v} [AddCommGroup M] [AddCommGroup Y]
  [DistribMulAction C M] [DistribMulAction J Y]
  {π : J →* C} {D E : AddSubgroup M} {n b c : ℕ}
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 139000
set_option synthInstance.maxSize 9500

abbrev Images (s : ImageSolver C M) (b : ℕ) :=
  ∀ (H : Subgroup C) [Finite H] (x : Input H)
    (Y : Type v) [AddCommGroup Y] [Finite Y] [DistribMulAction H Y] (R : Section H M Y)
    (P : Patch H Y) (w : Y), {a : P.Counted w b // a.reply = s H x Y R P w}

def Meter.image {s : Embedded C M} (a : Meter s b) : Images s.image b :=
  fun H _ x => a H x H.subtype H.subtype_injective

abbrev Charge (s : MatrixSolver.{u,v,w} C M) (b : ℕ) :=
  ∀ (Y : Type v) [AddCommGroup Y] [Finite Y] [DistribMulAction C Y] (R : Section C M Y)
    (J : Type u) [Group J] [Finite J] [DistribMulAction J Y] (x : Input J)
    (π : J →* C) (e : ∀ (g : J) (y : Y), g • y = π g • y) (P : Patch J Y) (w : Y),
    {a : P.Counted w b // a.reply = s Y R J x π e P w}

open Soluble.Linear

def byProjection {p : ℕ} [pr : Fact p.Prime] (k : ∀ x : M, p • x = 0)
    (tables : Tables.{u,w} C) {s : ImageSolver C M} (z : Images s b) :
    Charge (byImage k tables s) b := by
  intro Y _ _ _ R J _ _ _ x π eq P w
  letI : Finite π.range := Finite.of_surjective _ π.rangeRestrict_surjective
  letI modp : Module (ZMod p) Y := AddCommGroup.zmodModule (killed R k)
  letI dimp : FiniteDimensional (ZMod p) Y := Module.Finite.of_finite
  letI := (projectedPatch eq P).act
  let t := tables J x π
  let r := z π.range t.projected _ (finalSection eq P R)
    (projectedPatch eq P).descend ((QuotientAddGroup.mk' (transSpace eq P)) w)
  let lift := @Projection.restore J _ C _ Y _ _ _ π eq P x t p pr modp dimp w
  exact ⟨⟨lift r.1.reply,r.1.calls,r.1.within⟩,congrArg lift r.2⟩

def restrict {A : Type v} [AddCommGroup A] [DistribMulAction C A] (R : Section C M A)
    {s : MatrixSolver.{u,v,w} C M} (z : Charge s b) : Charge (s.down R) b :=
  fun Y _ _ _ q => z Y (R.trans q)

end QIso.MatrixCost


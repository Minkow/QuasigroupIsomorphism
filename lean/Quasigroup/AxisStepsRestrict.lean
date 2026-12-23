import Quasigroup.SliceLiftActive

/-! Changing the ambient group of a solver to a subgroup preserves the whole transporter and the compression bound. The new generating list has the same length. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction G X]
    {D E : AddSubgroup V} {p n e b : ℕ}
set_option maxHeartbeats 775000
variable (H : Subgroup G) (L : List H)

def linked : groupOf L ≃* groupOf (L.map H.subtype) :=
  ((groupOf L).equivMapOfInjective _ H.subtype_injective).trans
    (MulEquiv.subgroupCongr (Sims.project H.subtype L).symm)

theorem linked_act (x : groupOf (L.map H.subtype)) (v : V) :
    (linked H L).symm x • v = x • v := by
  obtain ⟨a,rfl⟩ := (linked H L).surjective x
  rw [MulEquiv.symm_apply_apply]
  rfl

def relay (P : Patch (groupOf L) V) : Patch (groupOf (L.map H.subtype)) V :=
  Patch.fromFunction (P.error ∘ (linked H L).symm) (by
    intro a b
    simp only [Function.comp_apply,map_mul,P.cocycle,linked_act])

theorem via_equiv {C W : Type*} [Group C] [Group W] [Finite C] [Finite W]
    (f : C ≃* W) {s : State C} (small : compressed s) :
    compressed (Sims.push f.toMonoidHom s) := by
  match s with
  | none => trivial
  | some (x,T) =>
    change 2 ^ (T.map f.toMonoidHom).length ≤ Nat.card W
    rw [List.length_map,←Nat.card_congr f.toEquiv]
    exact small

def restrict [Finite G] (solve : Calls.Solver G V) : Calls.Solver H V := by
  intro T P w
  let f := (linked H T).symm
  let y := solve _ (relay H T P) w
  refine ⟨Sims.push f.toMonoidHom y.val,?_,via_equiv f y.property.2⟩
  intro x
  rw [Sims.push_iff]
  constructor
  · intro t
    refine ⟨f.symm x,(y.property.1 _).mp ?_,f.apply_symm_apply _⟩
    change (relay H T P).error (f.symm x) = w
    rw [relay,Patch.fromFunction_value,Function.comp_apply]
    change P.error (f (f.symm x)) = _
    rwa [f.apply_symm_apply]
  rintro ⟨z,m,rfl⟩
  have e := (y.property.1 z).mpr m
  rw [relay,Patch.fromFunction_value] at e
  exact e

end QIso.AxisSteps


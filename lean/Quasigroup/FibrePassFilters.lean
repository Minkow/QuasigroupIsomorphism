import Quasigroup.BatchSliceArity
import Quasigroup.FibreLiftOne
import Quasigroup.BranchCount

/-! Build the two restrictions with the representative and generators actually returned. A unary restriction does not assert readiness of the next call. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePass
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 15200
open Short Schreier Gluing.Patch

variable (r : C.H) (L : List C.H)

def restrictBase (e : C.B.projected = coset r (groupOf L)) :
    Restriction C.D C.B (fun i => MonoidHom.id (C.K i)) where
  r := r
  W := groupOf L
  inj _ := Function.injective_id
  preserve x h := (Set.ext_iff.mp e _).mp (C.B.necessary x h)
  fibers x := by
    have u : r ∈ C.B.projected := (Set.ext_iff.mp e _).mpr
      (mem_coset.mpr ⟨_,Subgroup.one_mem _,mul_one _⟩)
    have h : r*C.D.shift x ∈ C.B.projected :=
      (C.B.projected_base (by rw [map_mul,C.D.projected,mul_one])).mpr u
    have t := (Set.ext_iff.mp e _).mp h
    change r⁻¹*(r*C.D.shift x) ∈ groupOf L at t
    rw [inv_mul_cancel_left] at t
    exact iff_of_true t ⟨x,rfl⟩

def restrictUnary (e : C.D.unaryTest C.B = coset r (groupOf L)) : C.UnaryPass where
  s := {
    r := r
    W := groupOf L
    inj _ := Subtype.val_injective
    preserve x h := (Set.ext_iff.mp e _).mp (C.D.unary_contains C.B x h)
    fibers := by
      intro x
      have u : r ∈ C.D.unaryTest C.B := (Set.ext_iff.mp e _).mpr
        (mem_coset.mpr ⟨_,Subgroup.one_mem _,mul_one _⟩)
      have t := C.localRows.unary_fiber _ u x
      rw [e] at t
      change r⁻¹*(r*C.D.shift x) ∈ groupOf L ↔ _ at t
      rwa [inv_mul_cancel_left] at t }
  test := e

def restrictRows (e : C.B.projected = coset r (groupOf L)) : C.BasePass := by
  let s := restrictBase r L e
  refine ⟨s,e,Local.model ?_ ?_⟩
  · intro h j good x
    change C.B.ok (r*(h.val*C.D.shift x)) j ↔ _
    rw [←mul_assoc]
    exact C.localRows _ _ good x
  intro h j
  have t : r*h.val ∈ C.B.projected :=
    (Set.ext_iff.mp e _).mpr (mem_coset.mpr ⟨_,h.property,rfl⟩)
  obtain ⟨g,eg,good⟩ := t j
  obtain ⟨x,rfl⟩ := (C.D.adjust _ _).mp eg.symm
  exact ⟨x,show C.B.ok (r*(h.val*C.D.shift x)) j by rwa [←mul_assoc]⟩

end QIso.FibrePass


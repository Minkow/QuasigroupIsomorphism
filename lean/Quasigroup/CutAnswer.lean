import Quasigroup.CutPlan

/-! Transfer a cocycle to the generated intersection inside the
fixed subgroup. Combine the branch representatives and generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Calls
open Short Glue Schreier Tensor
universe u v
variable {G : Type u} [Group G] [Finite G] {H J : Subgroup G} {b : ℕ}
    {M : Type v} [AddCommGroup M] [DistribMulAction G M]

namespace Split
variable (q : Split H J b) (P : Patch J M) (w : M)

def back : groupOf q.keys →* J where
  toFun x := ⟨x.val.val,(show x.val.val ∈ H ⊓ J by
    rw [←q.same]; exact ⟨x.val,x.property,rfl⟩).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Finite G] in
theorem back_iff (y : J) : (∃ x, q.back x = y) ↔ y.val ∈ H := by
  constructor
  · rintro ⟨x,rfl⟩
    exact x.val.property
  intro h
  have m : y.val ∈ (groupOf q.keys).map H.subtype := q.same.symm ▸
    (show y.val ∈ H ⊓ J from ⟨h,y.property⟩)
  obtain ⟨x,hx,e⟩ := m
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩

def restricted : Patch (groupOf q.keys) M :=
  Patch.fromFunction (fun x => P.error (q.back x)) (fun x y => by
    change P.error (q.back (x*y)) = _
    rw [map_mul,P.cocycle]; rfl)

omit [Finite G] in
theorem normalize (t : J) (x : groupOf q.keys) :
    (q.restricted P).error x = P.reset t w ↔ P.error (t*q.back x) = w := by
  unfold restricted
  rw [Patch.fromFunction_value,←sub_eq_zero,←smul_eq_zero_iff_eq (a := t),
    ←P.reset_identity,sub_eq_zero]

variable (solve : Solver H M)

def branch (t : J) : State J :=
  Records.shift t (Sims.push q.back (solve q.keys (q.restricted P) (P.reset t w)).val)

theorem branch_iff (t g : J) :
    (reply (q.branch P w solve t)).denotes g ↔ P.error g = w ∧ (t⁻¹*g).val ∈ H := by
  rw [branch,Records.shift_eq,Sims.push_iff,←q.back_iff]
  let o := solve q.keys (q.restricted P) (P.reset t w)
  constructor
  · rintro ⟨x,hx,e⟩
    refine ⟨?_,x,e⟩
    have f := (q.normalize P w t x).mp ((o.property.1 x).mpr hx)
    rwa [e,mul_inv_cancel_left] at f
  rintro ⟨h,⟨x,e⟩⟩
  refine ⟨x,(o.property.1 x).mp ((q.normalize P w t x).mpr ?_),e⟩
  rwa [e,mul_inv_cancel_left]

def branches := q.reps.map (q.branch P w solve)

theorem count : (q.branches P w solve).length ≤ b := by
  rw [branches,List.length_map]
  exact q.few

theorem united : (reply (Records.join (q.branches P w solve))).Correct
    (fun g => P.error g = w) := by
  let F : Goal J :=
    ⟨P.homogeneous,fun g => P.error g = w,fun _ h g => P.full_coset h g⟩
  apply Records.union_correct F
  intro g
  constructor
  · intro h
    obtain ⟨t,m,k⟩ := q.cover g
    exact ⟨_,List.mem_map.mpr ⟨t,m,rfl⟩,(q.branch_iff P w solve t g).mpr ⟨h,k⟩⟩
  rintro ⟨s,m,h⟩
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
  exact ((q.branch_iff P w solve t g).mp h).1

end Split
end QIso.Gluing.Calls

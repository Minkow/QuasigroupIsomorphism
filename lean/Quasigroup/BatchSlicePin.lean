import Quasigroup.BatchSliceLocal

/-! A one-coordinate request may include a coordinate outside the row, including an empty row. Then success just requires one legal tuple. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchSlice
open Equiv Glue Glue.Active Glue.Active.System
universe u v w t r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}
    {G : Type t} [Group G] {H : Type r} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 10500

def pin (D : Extension K π) (B : Extension.Tests π J) (g : H) (i : I)
    (z : K i) (j : J) :=
  ∃ y : ∀ k, K k, B.ok (g*D.shift y) j ∧ y i = z

variable (m : Local D B A) (g : H) (i : I) (z : K i) (j : J)

include m in
theorem local_pin : pin D B g i z j ↔
    ∃ x : Tuple K (strip j), B.ok (g*D.shift (extend (strip j) x)) j ∧
        ∀ h : i ∈ strip j, x ⟨i,h⟩ = z := by
  constructor
  · rintro ⟨y,t,e⟩
    exact ⟨_,(pad m g j y).mpr t,fun _ => e⟩
  rintro ⟨x,t,e⟩
  by_cases a : i ∈ strip j
  · exact ⟨_,t,(dif_pos a).trans (e a)⟩
  have out : read K (strip j) (Pi.mulSingle i z) = 1 :=
    funext fun k => Pi.mulSingle_eq_of_ne (show k.val ≠ i from fun q => a (q ▸ k.property)) z
  refine ⟨extend (strip j) x * Pi.mulSingle i z,same m g j _ _ ?_ t,?_⟩
  · rw [map_mul,out,mul_one]
  rw [Pi.mul_apply,Pi.mulSingle_eq_same,extend,dif_neg a,one_mul]

theorem unary (D : Extension K π) (B : Extension.Tests π J) (g : H) (x : ∀ i, K i) :
    g*D.shift x ∈ D.unaryTest B ↔ ∀ i j, pin D B g i (x i) j := by
  rw [D.unary_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  constructor
  · rintro ⟨y,u,v⟩
    exact ⟨x*y,by rwa [map_mul,←mul_assoc],by rw [Pi.mul_apply,v,mul_one]⟩
  rintro ⟨y,u,v⟩
  exact ⟨x⁻¹*y,by rwa [mul_assoc,←map_mul,mul_inv_cancel_left],
    by rw [Pi.mul_apply,Pi.inv_apply,v,inv_mul_cancel]⟩

end QIso.BatchSlice


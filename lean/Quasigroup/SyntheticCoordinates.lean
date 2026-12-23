import Quasigroup.ProjectiveInput

/-! Three elementary tests for membership in the span of two homogeneous vectors. They hold over arbitrary division rings. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

namespace Coordinates
open Submodule
variable {D Z : Type} [DivisionRing D] [AddCommGroup Z] [Module D Z]
  {x y z : Z}

theorem affine :
    (1,z) ∈ span D ({(1,x),(0,y)} : Set (D × Z)) ↔
      ∃ d : D, d • y + x = z := by
  rw [mem_span_pair]
  constructor
  · rintro ⟨a,b,t⟩
    have e : a * 1 + b * 0 = 1 := congrArg Prod.fst t
    have k : a • x + b • y = z := congrArg Prod.snd t
    have u : a = 1 := by simpa using e
    exact ⟨b,by rw [← k,u,one_smul,add_comm]⟩
  rintro ⟨d,rfl⟩
  exact ⟨1,d,Prod.ext (by change (1 : D)*1+d*0=1; simp)
    (by change (1 : D) • x + d • y = d • y + x; rw [one_smul,add_comm])⟩

theorem infinity :
    (0,z) ∈ span D ({(1,x),(0,y)} : Set (D × Z)) ↔
      ∃ d : D, d • y = z := by
  rw [mem_span_pair]
  constructor
  · rintro ⟨a,b,t⟩
    have e : a * 1 + b * 0 = 0 := congrArg Prod.fst t
    have k : a • x + b • y = z := congrArg Prod.snd t
    have u : a = 0 := by simpa using e
    exact ⟨b,by rw [← k,u,zero_smul,zero_add]⟩
  rintro ⟨d,rfl⟩
  exact ⟨0,d,Prod.ext (by change (0 : D)*1+d*0=0; simp)
    (by change (0 : D) • x + d • y = d • y; rw [zero_smul,zero_add])⟩

theorem both (u : D) :
    (u,z) ∈ span D ({(0,x),(0,y)} : Set (D × Z)) ↔
      u = 0 ∧ ∃ a b : D, a • x + b • y = z := by
  rw [mem_span_pair]
  constructor
  · rintro ⟨a,b,t⟩
    have e : a * 0 + b * 0 = u := congrArg Prod.fst t
    exact ⟨by simpa using e.symm,a,b,congrArg Prod.snd t⟩
  rintro ⟨rfl,a,b,t⟩
  exact ⟨a,b,Prod.ext (by change a*0+b*0=0; simp) t⟩

theorem change {u v w : Z} (m : ∃ a b : D, a • u + b • v = w)
    (n : ∃ a b : D, a • u + b • w = v) :
    span D ({u,v} : Set Z) = span D ({u,w} : Set Z) := by
  apply le_antisymm
  · exact span_le.mpr (by
      simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
      exact ⟨subset_span (by simp),mem_span_pair.mpr n⟩)
  exact span_le.mpr (by
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
    exact ⟨subset_span (by simp),mem_span_pair.mpr m⟩)

theorem pair {u v w : Z} (a : D) (n : a ≠ 0) (e : a • w + u = v) :
    span D ({u,v} : Set Z) = span D ({u,w} : Set Z) := by
  apply change
  · refine ⟨-a⁻¹,a⁻¹,?_⟩
    rw [← e,smul_add,inv_smul_smul₀ n,neg_smul]
    abel
  exact ⟨1,a,by rw [one_smul,add_comm,e]⟩

end Coordinates

end QIso.Geometry.Synthetic


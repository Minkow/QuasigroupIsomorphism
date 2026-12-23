import Quasigroup.FibrePinOff

/-! A point reads a coordinate if all off-axis generators fix it and no nonidentity shift on the given axis fixes it. Testing only these lists avoids a traversal of the full product. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePin
open Glue Glue.Active FibreAction FibreLink Equiv Short Schreier Finset
universe u
variable {I G H : Type u} [Group G] [Group H] {K : I → Type u} [∀ i, Group (K i)]
    {π : H →* G} (D : Extension K π) (B : Board H)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 350000
variable [Fintype I] [∀ i, Finite (K i)] (i : I)

def check (x : B.X) : Bool :=
  letI := B.labels.dec
  (off D i).all (fun h => decide (B.act h x = x)) &&
    (BatchSlice.list (K i)).all (fun z =>
      decide (B.act (D.shift (Pi.mulSingle i z)) x = x) == decide (z = 1))

theorem checked (x : B.X) :
    check D B i x = true ↔ Reads D B i x := by
  letI := B.labels.dec
  letI := B.action
  rw [check,Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨rest,one⟩ t
    have fixed : groupOf (off D i) ≤ stabilizes x :=
      (Subgroup.closure_le _).mpr fun h u =>
        (show B.act h x = x from of_decide_eq_true (rest h u))
    let z := Pi.mulSingle i (t i)
    have v : D.shift (z⁻¹*t) ∈ groupOf (off D i) := by
      refine (off_iff _ _ _).mpr ⟨_,rfl,?_⟩
      simp [z]
    have a : B.act (D.shift (z⁻¹*t)) x = x := fixed v
    have e : B.act (D.shift t) x = B.act (D.shift z) x := by
      rw [map_mul,map_inv,map_mul,map_inv,Perm.mul_apply] at a
      exact (B.act (D.shift z)).symm_apply_eq.mp a
    rw [e]
    exact decide_eq_decide.mp (beq_iff_eq.mp (one _ (BatchSlice.present _)))
  intro h
  constructor
  · intro g u
    obtain ⟨z,rfl,e⟩ := (off_iff D i g).mp (Subgroup.subset_closure u)
    exact decide_eq_true ((h _).mpr e)
  intro z _
  refine beq_iff_eq.mpr (decide_eq_decide.mpr ?_)
  rw [h,Pi.mulSingle_eq_same]

end QIso.FibrePin


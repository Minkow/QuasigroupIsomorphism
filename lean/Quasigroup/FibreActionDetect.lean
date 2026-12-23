import Quasigroup.FibreActionDown

/-! A label for coordinate i separates any two kernel tuples whose i-th entries differ. After quotienting it separates their cosets at that coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable {I : Type u} {K : I → Type u} [∀ i, Group (K i)]
    {p : H →* G} (D : Extension K p) (B : Board H)

def Reads (i : I) (y : B.X) :=
  ∀ x : ∀ a, K a, B.act (D.shift x) y = y ↔ x i = 1

def Detects := ∀ i, ∃ y, Reads D B i y

variable {D B} {i : I} {y : B.X} (r : Reads D B i y)

include r in
theorem distinguish (x z : ∀ a, K a) :
    B.act (D.shift x) y = B.act (D.shift z) y ↔ x i = z i := by
  have a := r (x⁻¹*z)
  rw [map_mul,map_inv,map_mul,map_inv,Perm.mul_apply,Pi.mul_apply,Pi.inv_apply,
    inv_mul_eq_one] at a
  exact (eq_comm.trans (B.act (D.shift x)).symm_apply_eq.symm).trans a

variable [D.denominator.Normal]

include r in
theorem quotient_read (x : ∀ a, K a) :
    down B D.denominator (D.shift x) (name B D.denominator y) =
      name B D.denominator y ↔ x i ∈ layer K i := by
  rw [fixes]
  constructor
  · rintro ⟨h,t,e⟩
    obtain ⟨z,s,rfl⟩ := Subgroup.mem_map.mp t
    have a := (distinguish r _ _).mp e
    exact a ▸ (Extension.killed z).mp (MonoidHom.mem_ker.mp s) i
  intro h
  let z : ∀ a, K a := Pi.mulSingle i (x i)
  refine ⟨D.shift z,(D.denom_iff z).mpr ((Extension.killed z).mpr ?_),
    (distinguish r _ _).mpr (Pi.mulSingle_eq_same _ _)⟩
  intro a
  by_cases b : a = i
  · subst a
    simpa only [z,Pi.mulSingle_eq_same] using h
  rw [show z a = 1 from Pi.mulSingle_eq_of_ne b _]
  exact Subgroup.one_mem _

end QIso.FibreAction


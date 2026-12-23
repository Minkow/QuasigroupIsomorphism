import Quasigroup.SignedReserve

/-! The two marked subgroups cover every elementary move of the
remaining group. This gives a direct replacement for the simplicity argument. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

variable {F : Component s I G} {C J B : Set I} {form : Bool}

namespace HasRoots
variable (h : HasRoots F form C) (E : Reserve C J i j)

def tag (d : Side) := (h.rotate d E).choose

theorem tag_mem (d : Side) : h.tag E d ∈ F.region form {i,j} :=
  (h.rotate d E).choose_spec.1

theorem in_factor (d : Side) : h.tag E d ∈ F.D := F.sub _ _ (h.tag_mem E d)

theorem tag_eq (d : Side) : acts (V I K) (h.tag E d) = turn s d i j :=
  (h.rotate d E).choose_spec.2

def shearGroup (d : Side) := F.unipotent d i j (h.tag E d)

theorem reaches (m : Permit form d e) (kJ : k ∈ J) (x : K) :
    ∃ g ∈ h.shearGroup E d, acts (V I K) g = push s d i (atom e k x) := by
  have ik : i ≠ k := fun t => E.out (t.symm ▸ kJ)
  have jk : j ≠ k := fun t => E.away (t.symm ▸ kJ)
  obtain ⟨u,b,t⟩ := h d e m i E.first k (E.inside kJ) ik x
  exact ⟨u,F.contains b (h.in_factor E d) t (h.tag_eq E d) E.separate ik jk,t⟩

theorem shear_sub (d : Side) : h.shearGroup E d ≤ F.D :=
  (orbitPart_le _ _).trans inf_le_right

theorem covered (u : g ∈ F.generators form J) : g ∈ iSup (h.shearGroup E) := by
  obtain ⟨ug,e,f,k,l,c,q,a,b,kl,t⟩ := u
  let d := opp e
  have first : Permit form d e := Or.inr (opp_opp e).symm
  have second : Permit form (opp d) f := by rw [show opp d = e from opp_opp e]; exact q
  obtain ⟨x,rfl⟩ := reach s d c
  obtain ⟨v,hv,n⟩ := h.reaches E first a x
  obtain ⟨w,hw,m⟩ := h.reaches E second b 1
  have eq := F.commutator (h.shear_sub E _ hv) (h.shear_sub E _ hw) ug n m t
    (fun ik => E.out (ik.symm ▸ a)) (fun il => E.out (il.symm ▸ b)) kl
  let U := iSup (h.shearGroup E)
  have vU : v ∈ U := le_iSup (h.shearGroup E) d hv
  have wU : w ∈ U := le_iSup (h.shearGroup E) (opp d) hw
  have z := U.mul_mem (U.mul_mem (U.mul_mem vU wU) (U.inv_mem vU)) (U.inv_mem wU)
  rwa [eq,mul_inv_cancel_right,mul_inv_cancel_right] at z

theorem cover : F.region form J ≤ iSup (h.shearGroup E) :=
  (Subgroup.closure_le _).mpr (fun _ u => h.covered E u)


end HasRoots

end QIso.Signed

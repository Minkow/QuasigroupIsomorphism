import Quasigroup.SignedPanelSupport

/-! Each pair separately recovers every retained root as a commutator of two corrected seeds. The argument uses only the allowed root types for the linear or split case. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SignedPanel
open Parabolic Parabolic.Side Detection Moving Signed CentralOrbit
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
    {s : Shape K} {i j k l : I} {d e : Side} {G : Type w} [Group G] [DistribMulAction G (V I K)]
    {F : Component s I G} {form : Bool} {J : Set I}
    (h : HasRoots F form Set.univ) (E : Reserve Set.univ J i j)
set_option maxHeartbeats 640000

def orbit (d : Side) := orbitPart (h.tag E d) (part F form J i j d)

theorem reaches (q : Permit form d e) (a : k ∈ J) (x : K) :
    ∃ g ∈ orbit h E d, acts (V I K) g = push s d i (atom e k x) := by
  have ik : i ≠ k := fun t => E.out (t.symm ▸ a)
  have jk : j ≠ k := fun t => E.away (t.symm ▸ a)
  obtain ⟨u,b,t⟩ := h d e q i E.first k (E.inside a) ik x
  have m : u ∈ F.region form (block J i j) :=
    Subgroup.subset_closure ⟨b,d,e,i,k,x,q,pair (by simp),rest a,ik,t⟩
  exact ⟨u,orbitPart_mem ⟨⟨root_lowers ik jk t,b⟩,m⟩
    (F.root_law b (h.in_factor E d) t (h.tag_eq E d) E.separate ik jk),t⟩

theorem sub (d : Side) : orbit h E d ≤ F.D :=
  (orbitPart_le ..).trans (inf_le_left.trans inf_le_right)

theorem spans : F.region form J ≤ iSup (orbit h E) := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨ug,e,f,k,l,c,q,a,b,kl,t⟩
  let d := opp e
  have first : Permit form d e := Or.inr (opp_opp e).symm
  have second : Permit form (opp d) f := by rw [show opp d = e from opp_opp e]; exact q
  obtain ⟨x,rfl⟩ := reach s d c
  obtain ⟨v,hv,n⟩ := reaches h E first a x
  obtain ⟨w,hw,m⟩ := reaches h E second b 1
  have eq := F.commutator (sub h E _ hv) (sub h E _ hw) ug n m t
    (fun ik => E.out (ik.symm ▸ a)) (fun il => E.out (il.symm ▸ b)) kl
  let U := iSup (orbit h E)
  have vU : v ∈ U := le_iSup (orbit h E) d hv
  have wU : w ∈ U := le_iSup (orbit h E) (opp d) hw
  have z := U.mul_mem (U.mul_mem (U.mul_mem vU wU) (U.inv_mem vU)) (U.inv_mem wU)
  rwa [eq,mul_inv_cancel_right,mul_inv_cancel_right] at z

end QIso.SignedPanel


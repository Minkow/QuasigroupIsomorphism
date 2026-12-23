import Quasigroup.SignedCover
import Quasigroup.SignedDescent
import Quasigroup.PerfectResidue

/-! In rank at least three every root is a commutator of two others.
This supplies perfection even in the small-characteristic cases. -/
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

variable {z v w : V I K}

open Separation

omit [DecidableEq I] in
theorem extra (size : 2 < C.ncard) (ne : i ≠ j) : ∃ k ∈ C, k ≠ i ∧ k ≠ j := by
  by_contra! n
  have sub : C ⊆ {i,j} := by
    intro k m
    rcases eq_or_ne k i with rfl|t
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (n k m t)
  exact size.not_ge ((Set.ncard_le_ncard sub).trans_eq (Set.ncard_pair ne))

theorem HasRoots.from_commutator (h : HasRoots F form C) (size : 2 < C.ncard)
    (m : g ∈ F.generators form C) :
    ∃ u ∈ F.region form C, ∃ v ∈ F.region form C, ⁅u,v⁆ = g := by
  obtain ⟨mg,e,f,i,j,c,q,a,b,ij,t⟩ := m
  obtain ⟨k,r,ki,kj⟩ := extra size ij
  let d := opp e
  have first : Permit form d e := Or.inr (opp_opp e).symm
  have second : Permit form (opp d) f := by rw [show opp d = e from opp_opp e]; exact q
  obtain ⟨x,rfl⟩ := reach s d c
  obtain ⟨u,mu,l⟩ := h _ _ first k r i a ki x
  obtain ⟨v,mv,n⟩ := h _ _ second k r j b kj 1
  have eq := F.commutator mu mv mg l n t ki kj ij
  refine ⟨u,Subgroup.subset_closure ⟨mu,_,_,_,_,_,first,r,a,ki,l⟩,
    v,Subgroup.subset_closure ⟨mv,_,_,_,_,_,second,r,b,kj,n⟩,?_⟩
  rw [commutatorElement_def,eq,mul_inv_cancel_right,mul_inv_cancel_right]

theorem HasRoots.perfect_top (h : HasRoots F form C) (size : 2 < C.ncard)
    (all : F.region form C = ⊤) : Perfect (⊤ : Subgroup G) := by
  unfold Perfect
  apply top_unique
  rw [←all]
  apply (Subgroup.closure_le _).mpr
  intro g m
  obtain ⟨u,a,v,b,rfl⟩ := h.from_commutator size m
  exact Subgroup.commutator_mem_commutator a b

theorem HasRoots.perfect (h : HasRoots F form C) (size : 2 < C.ncard) :
    Perfect (⊤ : Subgroup (F.region form C)) :=
  (h.descend le_rfl).perfect_top size (F.total _ _)

end QIso.Signed

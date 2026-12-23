import Quasigroup.SignedRegular
import Quasigroup.SignedReserve

/-! Restriction to a subgroup containing the retained elementary region
commutes with its formation and keeps all the prescribed roots. -/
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

def Component.descend (F : Component s I G) (H : Subgroup G) : Component s I H where
  D := F.D.subgroupOf H
  normal := F.normal.comap H.subtype
  inj g m t := Subtype.ext (F.inj g.val m t)
  iso g := F.iso g.val

theorem Component.descended (sub : F.region form J ≤ H) :
    (F.descend H).region form J = (F.region form J).subgroupOf H := by
  apply Subgroup.map_injective H.subtype_injective
  rw [Subgroup.map_subgroupOf_eq_of_le sub,region,MonoidHom.map_closure]
  unfold region
  congr 1
  ext g
  constructor
  · rintro ⟨u,t,rfl⟩
    exact t
  intro m
  exact ⟨⟨g,sub (Subgroup.subset_closure m)⟩,m,rfl⟩

theorem HasRoots.descend (h : HasRoots F form J) (sub : F.region form J ≤ H) :
    HasRoots (F.descend H) form J := by
  intro d e ok i a j b ij x
  obtain ⟨g,m,q⟩ := h d e ok i a j b ij x
  have t : g ∈ F.generators form J := ⟨m,d,e,i,j,x,ok,a,b,ij,q⟩
  exact ⟨⟨g,sub (Subgroup.subset_closure t)⟩,m,q⟩

theorem Component.total (F : Component s I G) (form : Bool) (J : Set I) :
    (F.descend (F.region form J)).region form J = ⊤ := by
  rw [Component.descended le_rfl,Subgroup.subgroupOf_self]

end QIso.Signed

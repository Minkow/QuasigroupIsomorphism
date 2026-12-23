import Quasigroup.SignedDescent
import Quasigroup.SiftCost

/-! One group element per field parameter and ordered pair of signed
indices gives a generating list. Disabled labels contribute the identity. -/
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

open Short Sims

scoped instance finiteSides : Fintype Side :=
  ⟨{pos,neg},fun d => by cases d <;> simp⟩

abbrev RootLabel (C K : Type*) := Side × Side × C × C × K

namespace HasRoots
variable (h : HasRoots F form C)

def letter (d e : Side) (i j : C) (x : K) : G :=
  if m : Permit form d e ∧ i.val ≠ j.val then
    (h d e m.1 _ i.property _ j.property m.2 x).choose
  else 1

theorem letter_mem (d e : Side) (i j : C) (x : K) :
    h.letter d e i j x ∈ F.region form C := by
  unfold letter
  split
  · rename_i m
    have u := (h d e m.1 _ i.property _ j.property m.2 x).choose_spec
    exact Subgroup.subset_closure ⟨u.1,d,e,_,_,_,m.1,i.property,j.property,m.2,u.2⟩
  exact one_mem _

variable [Finite K]

def list : List G :=
  letI := Fintype.ofFinite K
  (Finset.univ : Finset (RootLabel C K)).toList.map
    (fun ⟨d,e,i,j,x⟩ => h.letter d e i j x)

theorem list_length : h.list.length = 4*C.ncard^2*Nat.card K := by
  letI := Fintype.ofFinite K
  have e : Fintype.card Side = 2 := by decide
  simp only [list,List.length_map,Finset.length_toList,Finset.card_univ,
    RootLabel,Fintype.card_prod,e,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  ring

theorem in_list (m : g ∈ F.generators form C) : g ∈ h.list := by
  obtain ⟨mg,d,e,i,j,x,t,a,b,ne,eq⟩ := m
  letI := Fintype.ofFinite K
  refine List.mem_map.mpr ⟨(d,e,⟨i,a⟩,⟨j,b⟩,x),Finset.mem_toList.mpr (Finset.mem_univ _),?_⟩
  change h.letter d e ⟨i,a⟩ ⟨j,b⟩ x = g
  rw [letter,dif_pos (show Permit form d e ∧ i ≠ j from ⟨t,ne⟩)]
  have u := (h d e t i a j b ne x).choose_spec
  exact F.same u.1 mg (u.2.trans eq.symm)

theorem generates : groupOf h.list = F.region form C := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono (fun _ m => h.in_list m))
  intro g u
  obtain ⟨⟨d,e,i,j,x⟩,_,rfl⟩ := List.mem_map.mp u
  exact h.letter_mem d e i j x

end HasRoots

theorem joined_lists (S T : List G) : groupOf (S++T) = groupOf S ⊔ groupOf T := by
  have a : {g | g ∈ S++T} = {g | g ∈ S} ∪ {g | g ∈ T} := Set.ext fun _ => List.mem_append
  rw [groupOf,a,Subgroup.closure_union]
  rfl

end QIso.Signed

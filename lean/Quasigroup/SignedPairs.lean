import Quasigroup.SignedState

/-! An upper or lower pair referenced by the coefficient in its first
row. The other coefficient is determined by the pairing. -/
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

def mate (s : Shape K) (d : Side) (x : K) := weight s d x * sign s d

def pair (s : Shape K) (d : Side) (i j : I) (x : K) :=
  push s d i (atom d j (weight s d x))

theorem pair_apply (s : Shape K) (d : Side) (i j : I) (x : K) (v : V I K) :
    pair s d i j x v = v + atom d i (x * row (opp d) j v) +
      atom d j (mate s d x * row (opp d) i v) := by
  rw [pair,push_atom,weight_invol]
  rfl

theorem pair_fixed (s : Shape K) (d : Side) (i j k : I) (x y : K) :
    pair s d i j x (atom d k y) = atom d k y := by
  rw [pair_apply,row_opp,row_opp,mul_zero,mul_zero,map_zero,map_zero,add_zero,add_zero]

theorem pair_opposite (s : Shape K) (d : Side) (i j k : I) (x : K) (z : V I K) :
    row (opp d) k (pair s d i j x z) = row (opp d) k z := by
  rw [pair_apply,map_add,map_add,row_opp,row_opp,add_zero,add_zero]

theorem pair_hit (s : Shape K) (d : Side) (ij : i ≠ j) (x : K) (z : V I K) :
    row d i (pair s d i j x z) = row d i z + x * row (opp d) j z := by
  rw [pair_apply,map_add,map_add,row_self,row_away _ _ ij,add_zero]

theorem pair_far (s : Shape K) (d e : Side) (ki : k ≠ i) (kj : k ≠ j) (x : K) (z : V I K) :
    row e k (pair s d i j x z) = row e k z := by
  rw [pair_apply,map_add,map_add,row_away _ _ ki,row_away _ _ kj,add_zero,add_zero]

theorem HasRoots.restrict (h : HasRoots F form C) (inc : J ⊆ C) : HasRoots F form J :=
  fun d e m i hi j hj ne x => h d e m i (inc hi) j (inc hj) ne x

theorem HasRoots.paired (h : HasRoots F form J) (on : form = true)
    (d : Side) (hi : i ∈ J) (hj : j ∈ J) (ij : i ≠ j) (x : K) :
    ∃ g ∈ F.region form J, acts (V I K) g = pair s d i j x := by
  have q : Permit form d d := Or.inl on
  obtain ⟨g,m,t⟩ := h d d q i hi j hj ij (weight s d x)
  exact ⟨g,Subgroup.subset_closure ⟨m,d,d,i,j,_,q,hi,hj,ij,t⟩,t⟩


end QIso.Signed

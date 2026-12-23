import Quasigroup.SignedSignal
import Quasigroup.MarkerPower

/-! The two marked coordinates span the bottom of the flag. The middle
subspace is the common kernel of the two opposite readings. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

open Moving

def plane (K : Type u) [Field K] (d : Side) (i j : I) : AddSubgroup (V I K) where
  carrier := {v | ∃ x y, v = atom d i x + atom d j y}
  zero_mem' := ⟨0,0,by rw [map_zero,map_zero,zero_add]⟩
  add_mem' := by
    rintro _ _ ⟨x,y,rfl⟩ ⟨a,b,rfl⟩
    exact ⟨x+a,y+b,by rw [map_add,map_add,add_add_add_comm]⟩
  neg_mem' := by
    rintro _ ⟨x,y,rfl⟩
    exact ⟨-x,-y,by rw [map_neg,map_neg,neg_add]⟩

def wall (K : Type u) [Field K] (d : Side) (i j : I) : AddSubgroup (V I K) :=
  (row (K := K) (opp d) i).ker ⊓ (row (K := K) (opp d) j).ker

theorem in_first (d : Side) (i j : I) (x : K) : atom d i x ∈ plane K d i j :=
  ⟨x,0,by rw [map_zero,add_zero]⟩

theorem in_second (d : Side) (i j : I) (x : K) : atom d j x ∈ plane K d i j :=
  ⟨0,x,by rw [map_zero,zero_add]⟩

theorem in_wall (d : Side) (i j k : I) (x : K) : atom d k x ∈ wall K d i j :=
  ⟨row_opp d i k x,row_opp d j k x⟩

theorem in_far (d e : Side) (ik : i ≠ k) (jk : j ≠ k) (x : K) :
    atom e k x ∈ wall K d i j := ⟨row_away _ _ ik _,row_away _ _ jk _⟩

theorem washed_out {v : V I K} (m : v ∈ plane K d i j)
    (a : row d i v = 0) (b : row d j v = 0) (ij : i ≠ j) : v = 0 := by
  obtain ⟨x,y,rfl⟩ := m
  rw [map_add,row_self,row_away _ _ ij,add_zero] at a
  rw [map_add,row_self,row_away _ _ ij.symm,zero_add] at b
  rw [a,b,map_zero,map_zero,zero_add]

theorem remainder (d : Side) (ij : i ≠ j) (v : V I K) :
    v - atom (opp d) i (row (opp d) i v) - atom (opp d) j (row (opp d) j v) ∈ wall K d i j := by
  rw [wall,AddSubgroup.mem_inf,AddMonoidHom.mem_ker,AddMonoidHom.mem_ker]
  constructor <;> rw [map_sub,map_sub,row_self]
  · rw [row_away _ _ ij,sub_self,sub_zero]
  rw [row_away _ _ ij.symm,sub_zero,sub_self]


end QIso.Signed

import Quasigroup.SignedRegion

/-! Choose two distinct marker positions outside the remaining region.
The two marker elements are words of length two in the permitted root set. -/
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

structure Reserve (C J : Set I) (i j : I) : Prop where
  inside : J ⊆ C
  first : i ∈ C
  second : j ∈ C
  separate : i ≠ j
  out : i ∉ J
  away : j ∉ J

omit [DecidableEq I] [Fintype I] in
theorem Reserve.disjoint (E : Reserve C J i j) : Disjoint J ({i,j} : Set I) := by
  rw [Set.disjoint_left]
  rintro x h (rfl|m)
  · exact E.out h
  obtain rfl := Set.mem_singleton_iff.mp m
  exact E.away h

omit [DecidableEq I] [Fintype I] in
theorem Reserve.included (E : Reserve C J i j) : ({i,j} : Set I) ⊆ C := by
  rintro x (rfl|m)
  · exact E.first
  obtain rfl := Set.mem_singleton_iff.mp m
  exact E.second

theorem Reserve.anchor (E : Reserve C J i j) (g : G) (m : g ∈ F.region form J) :
    Anchored K i j g := fun _ _ => ⟨F.inactive E.out m _ _,F.inactive E.away m _ _⟩

namespace HasRoots
variable (h : HasRoots F form C)
include h

theorem move (d : Side) (a : i ∈ B) (b : j ∈ B) (ne : i ≠ j) (m : B ⊆ C) (x : K) :
    ∃ g ∈ F.region form B, acts (V I K) g = step s d i j x := by
  obtain ⟨g,t,l⟩ := h d (opp d) (Or.inr rfl) i (m a) j (m b) ne (weight s (opp d) x)
  exact ⟨g,Subgroup.subset_closure ⟨t,d,opp d,i,j,_,Or.inr rfl,a,b,ne,l⟩,l⟩

theorem rotate (d : Side) (E : Reserve C J i j) :
    ∃ g ∈ F.region form {i,j}, acts (V I K) g = turn s d i j := by
  obtain ⟨x,hx,u⟩ := h.move d (by simp : i ∈ ({i,j} : Set I)) (by simp)
    E.separate E.included 1
  obtain ⟨y,hy,v⟩ := h.move d (by simp : j ∈ ({i,j} : Set I)) (by simp)
    E.separate.symm E.included (-1)
  exact ⟨x*y,(F.region _ _).mul_mem hx hy,by rw [map_mul,u,v]; rfl⟩

end HasRoots

end QIso.Signed

import Quasigroup.SignedStart

/-! Normalize a hyperbolic pair. The first vector forces a unit pivot
for the second, and locking the first is built into the column procedure. -/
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

theorem State.peel (F : Component s I G) (h : State s form J g)
    (a : col K g pos i = atom pos i 1) (b : col K g neg i = atom neg i 1) :
    State s form (J \ {i}) g := by
  refine ⟨h.regular,?_⟩
  intro d k m x
  by_cases e : k = i
  · subst k
    cases d
    · exact (F.iso g).fixes a x
    exact (F.iso g).fixes b x
  exact h.out d k (fun t => m ⟨t,e⟩) x

namespace HasRoots
variable (h : HasRoots F form J) (t : State s form J g)
    (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j)
include h t hi hj ne

theorem first_half : ∃ u ∈ F.region form J, col K (u*g) pos i = atom pos i 1 := by
  obtain ⟨a,m,z⟩ := h.start hi hj ne t pos
  obtain ⟨b,n,_,e⟩ := h.column (t.change m) hi z hj ne
  exact ⟨b*a,(F.region _ _).mul_mem n m,by rw [mul_assoc,e]⟩

theorem peel : ∃ u ∈ F.region form J, State s form (J \ {i}) (u*g) := by
  obtain ⟨a,m,k⟩ := h.first_half t hi hj ne
  have one : row neg i (col K (a*g) neg i) = 1 :=
    ((F.iso (a*g)).reads (d := neg) k _).trans (row_self _ _ _)
  obtain ⟨b,n,lock,e⟩ := h.column (t.change m) hi one hj ne
  refine ⟨b*a,(F.region _ _).mul_mem n m,?_⟩
  rw [mul_assoc]
  apply ((t.change m).change n).peel F _ e
  rw [col_mul,k]
  exact lock

end HasRoots

end QIso.Signed

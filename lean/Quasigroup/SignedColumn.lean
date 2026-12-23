import Quasigroup.SignedSweep

/-! Normalize any column with unit pivot inside the allowed region.
Only one spare active index is needed, and the opposite vector stays fixed. -/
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

namespace HasRoots
variable (h : HasRoots F form J) (t : State s form J g)
    (hi : i ∈ J) (one : row d i (col K g d i) = 1)
include h t hi one

theorem clear_rows (S : Finset I) (part : ∀ k ∈ S, k ∈ J ∧ k ≠ i) :
    ∃ r ∈ F.region form J, Locks K d i r ∧
      row d i (col K (r*g) d i) = 1 ∧ ∀ k ∈ S, ∀ e, row e k (col K (r*g) d i) = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,one_mem _,one_smul _ _,?_,by simp⟩
    rw [one_mul,one]
  | @insert k S fresh ih =>
    obtain ⟨a,m,l,x,u⟩ := ih fun j hj => part j (Finset.mem_insert_of_mem hj)
    obtain ⟨hk,ne⟩ := part k (Finset.mem_insert_self ..)
    obtain ⟨b,n,p,y,z,w⟩ := h.sweep (t.change m) hi hk ne.symm x
    refine ⟨b*a,(F.region _ _).mul_mem n m,p.mul l,?_⟩
    rw [mul_assoc]
    refine ⟨y,?_⟩
    intro j hj e
    rcases Finset.mem_insert.mp hj with rfl|a'
    · exact z e
    exact (w j (part j hj).2 (fun c => fresh (c ▸ a')) e).trans (u j a' e)

theorem column (hj : j ∈ J) (ij : i ≠ j) :
    ∃ r ∈ F.region form J, Locks K d i r ∧ col K (r*g) d i = atom d i 1 := by
  let S := Finset.univ.filter (fun k => k ∈ J ∧ k ≠ i)
  obtain ⟨a,m,u,q,z⟩ := h.clear_rows t hi one S (fun _ a => (Finset.mem_filter.mp a).2)
  have off (k : I) (ne : k ≠ i) (e : Side) : row e k (col K (a*g) d i) = 0 := by
    by_cases Y : k ∈ J
    · exact z k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Y,ne⟩) e
    exact (t.change m).remote_row F hi Y d e
  obtain ⟨b,n,v,k⟩ := h.finish (t.change m) hi hj ij q off
  exact ⟨b*a,(F.region _ _).mul_mem n m,v.mul u,by rw [mul_assoc,k]⟩

end HasRoots

end QIso.Signed

import Quasigroup.SignedPivot

/-! One elementary move clears a row. In form type one more clears its
partner. The pivot, the protected vector and every earlier zero are retained. -/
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

theorem HasRoots.other_row (h : HasRoots F form J) (t : State s form J g)
    (hi : i ∈ J) (hk : k ∈ J) (ne : i ≠ k)
    (one : row d i (col K g d i) = 1) :
    ∃ r ∈ F.region form J, Locks K d i r ∧
      row (opp d) k (col K (r*g) d i) = 0 ∧
      (∀ l, row d l (col K (r*g) d i) = row d l (col K g d i)) ∧
      ∀ l, l ≠ i → l ≠ k → ∀ e, row e l (col K (r*g) d i) = row e l (col K g d i) := by
  by_cases on : form = true
  · obtain ⟨r,a,b⟩ := h.paired on (opp d) hk hi ne.symm (-row (opp d) k (col K g d i))
    refine ⟨r,a,(DFunLike.congr_fun b _).trans (pair_fixed ..),?_⟩
    rw [col_mul,show r • col K g d i = _ from DFunLike.congr_fun b (col K g d i)]
    refine ⟨?_,?_,fun l li lk e => pair_far _ _ _ lk li _ _⟩
    · rw [pair_hit _ _ ne.symm,opp_opp,one,mul_one,add_neg_cancel]
    intro l
    simpa only [opp_opp] using pair_opposite s (opp d) k i l
      (-row (opp d) k (col K g d i)) (col K g d i)
  have u : form = false := by cases form <;> simp_all only [not_true_eq_false]
  refine ⟨1,one_mem _,one_smul _ _,?_⟩
  rw [one_mul]
  exact ⟨t.linear_row u _ _ _,fun _ => rfl,fun _ _ _ _ => rfl⟩

theorem HasRoots.sweep (h : HasRoots F form J) (t : State s form J g)
    (hi : i ∈ J) (hk : k ∈ J) (ne : i ≠ k)
    (one : row d i (col K g d i) = 1) :
    ∃ r ∈ F.region form J, Locks K d i r ∧
      row d i (col K (r*g) d i) = 1 ∧ (∀ e, row e k (col K (r*g) d i) = 0) ∧
      ∀ l, l ≠ i → l ≠ k → ∀ e, row e l (col K (r*g) d i) = row e l (col K g d i) := by
  obtain ⟨a,m,u⟩ := h.move d hk hi ne.symm (Set.Subset.refl J) (-row d k (col K g d i))
  have lock : Locks K d i a := (DFunLike.congr_fun u _).trans (step_anchor _ _ ne _ _)
  have w : col K (a*g) d i = step s d k i (-row d k (col K g d i)) (col K g d i) :=
    (col_mul ..).trans (DFunLike.congr_fun u _)
  have same : row d i (col K (a*g) d i) = 1 := by rw [w,step_miss _ _ ne,one]
  have null : row d k (col K (a*g) d i) = 0 := by
    rw [w,step_hit,one,mul_one,add_neg_cancel]
  obtain ⟨b,n,v,z,same',far⟩ := h.other_row (t.change m) hi hk ne same
  refine ⟨b*a,(F.region _ _).mul_mem n m,v.mul lock,?_⟩
  rw [mul_assoc]
  refine ⟨(same' i).trans same,?_,?_⟩
  · intro e
    rcases eq_or_ne e d with rfl|ne'
    · exact (same' k).trans null
    have eq : e = opp d := by cases e <;> cases d <;> first | rfl | exact (ne' rfl).elim
    rw [eq,z]
  intro l li lk e
  rw [far l li lk,w,row_step _ _ _ lk.symm li.symm]


end QIso.Signed

import Quasigroup.SignedDiagonal

/-! Finish the reduction on the last active pair of a column. The
linear case has zero opposite entry and uses no trace correction. -/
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

omit [Fintype I] [DecidableEq I] in
theorem rows (h : ∀ d i, row d i z = row d i v) : z = v :=
  Prod.ext (funext (h pos)) (funext (h neg))

omit [Fintype I] in
theorem col_pivot (one : row d i z = 1) (off : ∀ k, k ≠ i → ∀ e, row e k z = 0) :
    z = pivot d i (row (opp d) i z) := by
  apply rows
  intro e k
  rcases eq_or_ne k i with rfl|ne
  · rcases eq_or_ne e d with rfl|ne
    · exact one.trans (pivot_row _ _ _).symm
    have t : e = opp d := by cases d <;> cases e <;> first | rfl | exact (ne rfl).elim
    rw [t,pivot_other]
  rw [off k ne,pivot,map_add,row_away _ _ ne,row_away _ _ ne,zero_add]

theorem self_zero (s : Shape K) (d : Side) (i : I) (x : K) :
    s.form (atom d i x) (atom d i x) = 0 := by
  have h := signal_atom s d i x (atom d i x)
  rw [row_opp,mul_zero] at h
  exact neg_eq_zero.mp h

theorem HasRoots.finish (h : HasRoots F form J) (t : State s form J g)
    (hi : i ∈ J) (hj : j ∈ J) (ij : i ≠ j) (one : row d i (col K g d i) = 1)
    (off : ∀ k, k ≠ i → ∀ e, row e k (col K g d i) = 0) :
    ∃ r ∈ F.region form J, Locks K d i r ∧ col K (r*g) d i = atom d i 1 := by
  let y := row (opp d) i (col K g d i)
  have m : col K g d i = pivot d i y := col_pivot one off
  by_cases no : form = false
  · have z : y = 0 := t.linear_row no _ _ _
    refine ⟨1,one_mem _,one_smul _ _,?_⟩
    rw [one_mul,m,z,pivot,map_zero,add_zero]
  have yes : form = true := by cases form <;> simp_all only [not_true_eq_false]
  have q : s.form (pivot d i y) (pivot d i y) = 0 := by
    rw [←m,col,F.iso,self_zero]
  have u : s.Skew → singular (pivot d i y) = 0 := by
    intro sk
    rw [←m,t.quadratic sk]
  obtain ⟨x,kill⟩ := trace_pivot d i y q u
  obtain ⟨r,a,b,l⟩ := h.diag yes hi hj ij d x
  refine ⟨r,a,b,?_⟩
  rw [col_mul,l,one,m,mul_one,pivot,add_assoc,←map_add,kill,map_zero,add_zero]


end QIso.Signed

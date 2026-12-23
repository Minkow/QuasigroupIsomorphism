import Quasigroup.ReturnConvex

/-! Unnormalized sums of all words. Convolution with an indicator computes all final counts from the corresponding set of starting points. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Returns
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [Fintype X]
  (A : Finset X) (f g : X → ℝ)

theorem push_sum : ∑ x, push A f x = num A * ∑ x, f x := by
  rw [← num_const]
  simp only [push]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => (Equiv.subRight a).sum_comp f

omit [Fintype X] in
theorem push_commutes (B : Finset X) : push B (push A f) = push A (push B f) := by
  funext x
  simp only [push]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg f (sub_right_comm x j i)

omit [Fintype X] in
theorem commute (B : Finset X) (s : ℕ) :
    push B (steps A f s) = steps A (push B f) s := by
  induction s with
  | zero => rfl
  | succ i ih => rw [steps,steps,push_commutes,ih]

def ind (B : Finset X) (x : X) := tag (x ∈ B)
def raw (n : ℕ) := steps A (ind {0}) n

omit [AddCommGroup X] [Fintype X] in
theorem ind_at {B : Finset X} {x : X} (h : x ∈ B) : ind B x = 1 := if_pos h

omit [AddCommGroup X] [Fintype X] in
theorem ind_out {B : Finset X} {x : X} (h : x ∉ B) : ind B x = 0 := if_neg h

omit [AddCommGroup X] in
theorem sum_ind : ∑ x, ind A x = num A := by
  classical
  simpa only [ind, show univ.filter (fun x => x ∈ A) = A by ext; simp] using
    (num_sum univ (fun x => x ∈ A)).symm

omit [AddCommGroup X] in
theorem norm_ind : normSq (ind A) = num A := by
  refine Eq.trans ?_ (sum_ind A)
  apply sum_congr rfl
  intro x _
  by_cases t : x ∈ A <;> simp [ind,tag,t]

omit [Fintype X] in
theorem origin : push A (ind {0}) = ind A := by
  classical
  funext x
  simp [push,ind,tag,sub_eq_zero]

omit [Fintype X] in
theorem shift (B : Finset X) (s : ℕ) :
    push B (raw A s) = steps A (ind B) s := by
  rw [raw,commute,origin]

theorem raw_mass (s : ℕ) : ∑ x, raw A s x = num A^s := by
  induction s with
  | zero =>
    change ∑ x, ind ({0} : Finset X) x = _
    rw [sum_ind]
    simp [num]
  | succ s ih =>
    change ∑ x, push A (raw A s) x = _
    rw [push_sum,ih,pow_succ']

omit [Fintype X] in
theorem raw_nn (s : ℕ) (x : X) : 0 ≤ raw A s x := by
  induction s generalizing x with
  | zero => exact pos _
  | succ s ih => exact sum_nonneg fun _ _ => ih _

omit [Fintype X] in
theorem raw_cap (B : Finset X) (s : ℕ) (x : X) :
    push B (raw A s) x ≤ num A ^ s := by
  rw [shift]
  induction s generalizing x with
  | zero => rw [steps,pow_zero]; exact cap _
  | succ s ih =>
    rw [steps,pow_succ']
    exact few fun _ _ => ih _

end QIso.Returns


import Quasigroup.CorrectWalk

/-! A single loop over addresses and basis directions checks the difference table. Consistency includes the wrap around a cyclic coordinate. -/
set_option autoImplicit false
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]


def Valid (c : Coeff n r) :=
  ∀ x : Address n r, ∀ i : Fin r, read c (x+axis i) =
    read c x + (c.1 i + ∑ j, x j * c.2 i j)

instance validTest (c : Coeff n r) : Decidable (Valid c) := by unfold Valid; infer_instance

theorem store_valid {q : Address n r → ZMod n} (u : Degree 2 q) : Valid (store q) := by
  intro x i
  rw [rebuild u,rebuild u]
  simp only [store,← step u]
  simp only [fwdDiff]
  abel

omit [NeZero n] in
theorem slope {c : Coeff n r} (h : Valid c) (i : Fin r) :
    Degree 1 (fwdDiff (axis i) (read c)) := by
  have z : fwdDiff (axis i) (read c) = fun x => c.1 i + ∑ j, x j*c.2 i j := by
    funext x
    simp only [fwdDiff,h x i,add_sub_cancel_left]
  rw [z]
  intro t
  have a : fwdDiff t (fun x => c.1 i + ∑ j, x j*c.2 i j) =
      fun _ : Address n r => ∑ j, t j * c.2 i j := by
    funext x
    simp only [fwdDiff,Pi.add_apply,add_mul,sum_add_distrib]
    abel
  rw [a]
  exact Degree.const _ _

theorem valid_degree {c : Coeff n r} (h : Valid c) : Degree 2 (read c) := by
  have b (L : List (Fin r)) : Degree 1 (fwdDiff (position n L) (read c)) := by
    induction L with
    | nil =>
      have e : fwdDiff (position n ([] : List (Fin r))) (read c) = fun _ => 0 := by
        funext x
        simp [fwdDiff,position]
      rw [e]
      exact Degree.const _ _
    | cons i L ih =>
      have e : fwdDiff (position n (i::L)) (read c) = fun x =>
          fwdDiff (axis i) (read c) (x+position n L) + fwdDiff (position n L) (read c) x := by
        funext x
        rw [show position n (i::L) = position n L+axis i by simp [position,add_comm]]
        simp only [fwdDiff,← add_assoc]
        abel
      rw [e]
      exact ((slope h i).shift _).add ih
  intro x
  simpa only [endpoint] using b (path x)

end QIso.Correct


import Supplement.PolarPair.Packet
import Mathlib.GroupTheory.Perm.Fin

/-!
# Positions in the signed cycle

At the smallest permitted rank the third shift of the last
residual position can wrap to zero. It cannot land at three.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Equiv.Perm
variable {n s : ℕ} {i j : Fin n}

theorem cyclic (r : 2 ≤ n) : (finRotate n).IsCycleOn ↑(Finset.univ : Finset (Fin n)) := by
  have e : (↑((finRotate n).support) : Set (Fin n)) = {x | finRotate n x ≠ x} :=
    Set.ext fun _ => mem_support
  rw [←support_finRotate_of_le r,e]
  exact (isCycle_finRotate_of_le r).isCycleOn

theorem shifted (h : i.val + s < n) : ((finRotate n ^ s) i).val = i.val + s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ',mul_apply]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have e := ih (by omega)
      have t := finRotate_of_lt (n := n) (k := ((finRotate (n+1) ^ s) i).val) (by omega)
      rw [t]
      exact congrArg Nat.succ e

theorem wrapped (h : i.val + s = n) : ((finRotate n ^ s) i).val = 0 := by
  cases s with
  | zero => omega
  | succ k =>
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have t : (finRotate (n+1) ^ k) i = Fin.last n :=
        Fin.ext ((shifted (by omega : i.val + k < n+1)).trans (by simp; omega))
      rw [pow_succ',mul_apply,t,finRotate_last]
      rfl

theorem position (m : 16 ≤ n) {a b : Fin 16} (d : a.val + s = b.val) :
    (finRotate n ^ s) (site m a) = site m b := by
  apply Fin.ext
  exact (shifted (by change a.val + s < n; omega)).trans d

theorem clear_last (m : 16 ≤ n) (a : s ≤ 3) (r : j.val ≤ 3) (p : s ≤ 2 ∨ j.val ≠ 0)
    (b : Fin 4) : (finRotate n ^ s) (last m b) ≠ j := by
  intro e
  have t : (last m b).val = 10+b.val := rfl
  by_cases h : (last m b).val + s < n
  · have v := shifted h
    rw [e] at v
    omega
  have v := wrapped (by omega : (last m b).val + s = n)
  rw [e] at v
  omega

end QIso.Supplement.PolarPair

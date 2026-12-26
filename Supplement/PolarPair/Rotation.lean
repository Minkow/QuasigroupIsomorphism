import Supplement.PolarPair.Packet
import Mathlib.GroupTheory.Perm.Fin

/-!
# Positions in the signed cycle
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

theorem position (m : 4 ≤ n) {a b : Fin 4} (d : a.val + s = b.val) :
    (finRotate n ^ s) (site m a) = site m b := by
  apply Fin.ext
  exact (shifted (by change a.val + s < n; omega)).trans d

theorem successor (m : 4 ≤ n) {a b : Fin 4} (d : a.val + 1 = b.val) :
    finRotate n (site m a) = site m b := by
  simpa only [pow_one] using position m d

theorem away (m : 4 ≤ n) (i : Fin n) : i ≠ finRotate n i := by
  have t : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).Nontrivial :=
    ⟨site m 0,Finset.mem_univ _,site m 1,Finset.mem_univ _,apart m (by decide)⟩
  exact ((cyclic (by omega)).apply_ne t (Finset.mem_univ i)).symm

end QIso.Supplement.PolarPair

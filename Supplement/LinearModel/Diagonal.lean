import Supplement.LinearModel.Propagation
import Supplement.Abelian.Pairs
import Supplement.Abelian.Shift

/-!
# Diagonals and signed interchanges in SL

An auxiliary coordinate absorbs the reciprocal scalar. Interchanging
two other coordinates acts without signs on these diagonals.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable (h : 5 ≤ Fintype.card N) {r : N}
open LinearPair
attribute [local instance] BlockTest.Standard.naturalAction

def diag (ij : i ≠ j) : Kˣ →* SpecialLinearGroup N K where
  toFun := (std K h).torus ij
  map_one' := (std K h).identity ij
  map_mul' := torus_mul h ij

def turn (K : Type u) [Field K] (ij : i ≠ j) := (std K h).turn ij 1

theorem interchanges (K : Type u) [Field K]
    (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
    Commute (turn h K ij) (turn h K kl) := by
  have e := ((std K h).turn_weight ij 1).turn kl 1
  simp only [Equiv.swap_apply_of_ne_of_ne ik.symm jk.symm,
    Equiv.swap_apply_of_ne_of_ne il.symm jl.symm,signs,if_neg ik.symm,
    if_neg il.symm,if_neg jk.symm,if_neg jl.symm,one_mul,div_one] at e
  exact mul_inv_eq_iff_eq_mul.mp e

theorem triangle (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r) (a : Kˣ) :
    diag h ir a = diag h jr a * diag h ij a := by
  apply Special.columns
  intro k
  change (std K h).π ((std K h).torus ir a) • Special.axis K k =
    (std K h).π ((std K h).torus jr a * (std K h).torus ij a) • Special.axis K k
  funext t
  rw [map_mul,MulAction.mul_smul]
  have e {u v : N} (uv : u ≠ v) (w : N → K) :
      ((std K h).π ((std K h).torus uv a) • w) t = (scalars u v a t : K) * w t :=
    (std K h).torus_weight uv a w t
  rw [e,e,e]
  by_cases ti : t = i
  · subst t; simp [scalars,ij,ir]
  by_cases tj : t = j
  · subst t; simp [scalars,ij.symm,jr]
  simp [scalars,ti,tj]

theorem scale_root (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r) (a : Kˣ) :
    ⁅diag h ij a,move K ir 1⁆ = move K ir ((a : K)-1) := by
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,add_move,sub_add_cancel]
  change MulAut.conj ((std K h).torus ij a) (move K ir 1) = _
  simpa only [scalars,ite_true,if_neg ir.symm,if_neg jr.symm,mul_one,
    Equiv.refl_apply,Units.val_one,div_one] using
    LinearPair.conjugate h ((std K h).torus_weight ij a) ir 1

variable [Finite K]

theorem commute_diag (ij : i ≠ j) (kl : k ≠ l) (a b : Kˣ) :
    Commute (diag h ij a) (diag h kl b) := by
  exact mul_inv_eq_iff_eq_mul.mp
    ((std K h).move_diag ((std K h).torus_weight ij a) kl b)

theorem swap_diag (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r) (a : Kˣ) :
    MulAut.conj (turn h K ij) (diag h ir a) = diag h jr a := by
  simpa only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ir.symm jr.symm] using
    (std K h).move_diag ((std K h).turn_weight ij 1) ir a

theorem skip_diag (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (a : Kˣ) : Commute (turn h K ij) (diag h kl a) := by
  have e := (std K h).move_diag ((std K h).turn_weight ij 1) kl a
  simp only [Equiv.swap_apply_of_ne_of_ne ik.symm jk.symm,
    Equiv.swap_apply_of_ne_of_ne il.symm jl.symm] at e
  exact mul_inv_eq_iff_eq_mul.mp e

omit [Finite K] in
theorem per_diag (ij : i ≠ j) (a : Kˣ) : diag h ij a ^ (Nat.card K-1) = 1 := by
  rw [←map_pow,←Nat.card_units,pow_card_eq_one',map_one]

end QIso.Supplement.LinearModel

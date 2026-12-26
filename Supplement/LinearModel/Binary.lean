import Supplement.LinearModel.Propagation
import Supplement.Abelian.Pairs

/-!
# Order three blocks in characteristic two

Two opposite elementary involutions generate an element inverted by
either of them. Its commutator with a suitable external root still
produces a single root.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V} {x y : SpecialLinearGroup N K}

def cycle (K : Type u) [Field K] (ij : i ≠ j) := move K ij 1 * move K ij.symm 1

theorem skip (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l)
    (a : K) (jk : j ≠ k) (jl : j ≠ l) : Commute (move K ij a) (cycle K kl) :=
  (parallel ij kl il jk a 1).mul_right (parallel ij kl.symm ik jl a 1)

theorem together (K : Type u) [Field K] (ij : i ≠ j) (kl : k ≠ l)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
    Commute (cycle K ij) (cycle K kl) :=
  (skip ij kl ik il 1 jk jl).mul_left (skip ij.symm kl jk jl 1 ik il)

theorem external_root (K : Type u) [Field K] (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ⁅cycle K ij,move K jk 1⁆ = move K ik 1 := by
  have c := parallel ij.symm jk jk ij (1 : K) 1
  rw [cycle,distribute (by rw [commutatorElement_eq_one_iff_mul_comm.mpr c.eq]
                           exact Commute.one_right _),
    commutatorElement_eq_one_iff_mul_comm.mpr c.eq,one_mul,across ik,one_mul]

theorem cycles_move (room : 7 ≤ Fintype.card N) (m : MovingPairs R)
    (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
    ¬ Apart R (cycle K ij) (cycle K kl) := by
  intro a
  obtain ⟨t,ti,tj,tk,tl,_,_⟩ := spare room i j k l i j
  obtain ⟨u,ui,_,uk,ul,ut,_⟩ := spare room i j k l t t
  have d := a.right (skip tj.symm kl jk jl 1 tk tl)
  rw [external_root K ij ti.symm tj.symm] at d
  have b := (d.flip (skip ti.symm kl ik il 1 tk tl)).right
    (parallel ul.symm ti.symm tl.symm ui 1 _)
  rw [external_root K kl uk.symm ul.symm] at b
  exact m uk.symm ti.symm ik.symm tk.symm ui ut one_ne_zero one_ne_zero b

variable [CharP K 2]

theorem involution (K : Type u) [Field K] [CharP K 2] (ij : i ≠ j) :
    (move K ij 1)⁻¹ = move K ij 1 := by
  apply inv_eq_of_mul_eq_one_right
  have t : (1:K)+1 = 0 := by simpa only [CharTwo.neg_eq] using neg_add_cancel (1:K)
  rw [add_move,t]
  exact LinearPair.zero K ij

theorem invert (K : Type u) [Field K] [CharP K 2] (ij : i ≠ j) :
    MulAut.conj (move K ij 1) (cycle K ij) = (cycle K ij)⁻¹ := by
  rw [MulAut.conj_apply,cycle,_root_.mul_inv_rev,involution,involution,←mul_assoc]
  have e : move K ij 1 * move K ij 1 = 1 := by
    exact (congrArg (· * move K ij 1) (involution K ij).symm).trans (inv_mul_cancel _)
  rw [e,one_mul]

theorem cube (K : Type u) [Field K] [CharP K 2] (h : 5 ≤ Fintype.card N)
    (ij : i ≠ j) : (cycle K ij)^3 = 1 := by
  have b := (LinearPair.std K h).braid ij 1
  simp only [Cover.turn,LinearPair.root h,Units.val_one,inv_one,CharTwo.neg_eq] at b
  let e := move K ij 1
  let f := move K ij.symm 1
  have t : e*e = 1 := (congrArg (· * e) (involution K ij).symm).trans (inv_mul_cancel _)
  have u : f*f = 1 := (congrArg (· * f) (involution K ij.symm).symm).trans (inv_mul_cancel _)
  change (e*f)^3 = 1
  change e*f*e = f*e*f at b
  rw [show (e*f)^3 = e*f*e*(f*e*f) by simp [pow_succ,mul_assoc],b]
  simp only [mul_assoc]
  rw [←mul_assoc f f, u,one_mul,←mul_assoc e e,t,one_mul,u]

end QIso.Supplement.LinearModel

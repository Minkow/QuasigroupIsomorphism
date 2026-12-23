import Quasigroup.ScoreHistogram

/-! Tabulate the weight once per modulus. Evaluating any further score takes one pass over the sample followed by a double sum over residues. -/
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
variable {X : Type u} [Fintype X] (g : X → ℤ) (q : X → ZMod n)

def weights (n : ℕ) [NeZero n] : Vector ℤ n :=
  Vector.ofFn (fun i : Fin n => weight (i.val : ZMod n))

theorem weights_eq (t : ZMod n) : atIndex (weights n) t = weight t := by
  rw [atIndex,weights,Vector.getElem_ofFn]
  exact congrArg weight (ZMod.natCast_zmod_val t)

def evaluate (W v : Vector ℤ n) :=
  ∑ a : ZMod n, ∑ b : ZMod n, atIndex v a * atIndex v b * atIndex W (b-a)

def fast (W : Vector ℤ n) (l : List X) := evaluate W (histogram g q l)

theorem grouped (F : ZMod n → ℤ) :
    ∑ a, mass g q a * F a = ∑ x, g x * F (q x) := by
  rw [← sum_fiberwise univ q (fun x => g x * F (q x))]
  refine sum_congr rfl fun a _ => ?_
  rw [mass,sum_mul]
  exact sum_congr rfl fun x e => by rw [(mem_filter.mp e).2]

theorem regroup :
    ∑ a, ∑ b, mass g q a * mass g q b * weight (b-a) = raw g q := by
  have u (a) :
      ∑ b, mass g q a * mass g q b * weight (b-a) =
        mass g q a * (∑ y, g y * weight (q y-a)) := by
    simp only [mul_assoc,← mul_sum]
    rw [grouped g q (fun t => weight (t-a))]
  simp_rw [u]
  rw [grouped g q (fun a => ∑ y, g y * weight (q y-a))]
  simp only [raw,mul_sum,mul_assoc]

theorem fast_eq [DecidableEq X] (l : List X) (nodup : l.Nodup) (all : ∀ x, x ∈ l) :
    fast g q (weights n) l = raw g q := by
  simp only [fast,evaluate,histogram_eq g q l nodup all,weights_eq,regroup]

end QIso.Fourier.Score


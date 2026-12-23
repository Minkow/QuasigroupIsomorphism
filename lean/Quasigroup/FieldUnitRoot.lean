import Quasigroup.ReadRoot
import Quasigroup.NormPreimage

/-! Discharge the small-root requests by trace slicing over the
prime field. The coefficient field itself is never listed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FieldRoot
open Polynomial Module
universe u v w
variable {K : Type u} [Field K]
variable [Finite K] {F : Type v} [Field F] [Algebra F K]

variable [Finite F] [Algebra.IsSeparable F K] {ι : Type w} [Fintype ι] (b : Basis ι F K)

def binomial (d : ℕ) (x : Kˣ) := (solve b (X^d - C x.val)).getD 0

theorem power_test (d : ℕ) (x : Kˣ) (ex : ∃ y : Kˣ, y^d = x) :
    (binomial b d x)^d = x.val := by
  have c := correct b (X^d - C x.val)
  unfold binomial
  cases e : solve b (X^d - C x.val) with
  | none =>
    rw [e] at c
    obtain ⟨y,hy⟩ := ex
    exact (c ⟨y.val,by rw [IsRoot,eval_sub,eval_pow,eval_X,eval_C,
      ← Units.val_pow_eq_pow_val,hy,sub_self]⟩).elim
  | some y =>
    rw [e] at c
    have h : IsRoot (X^d - C x.val) y := c
    rwa [IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at h

def getUnit (d : ℕ) (x : Kˣ) : Kˣ :=
  if h : binomial b d x ≠ 0 then Units.mk0 _ h else 1

theorem getUnit_test (m : ℕ) : SmallRoots.RootTest m (getUnit b) := by
  intro d x lo _ ex
  have e := power_test b d x ex
  have ne : binomial b d x ≠ 0 := fun z => x.ne_zero
    (e.symm.trans (by rw [z,zero_pow (by omega : d ≠ 0)]))
  apply Units.ext
  rw [getUnit,dif_pos ne,Units.val_pow_eq_pow_val]
  exact e

def prime (K : Type u) [Field K] [Finite K] : ℕ → Kˣ → Kˣ := by
  let p := ringChar K
  letI : Fact p.Prime := ⟨CharP.char_is_prime K _⟩
  letI := ZMod.algebra K p
  letI : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  exact getUnit (finBasis (ZMod p) K)

theorem prime_ok (m : ℕ) : SmallRoots.RootTest m (prime K) := by
  let p := ringChar K
  letI : Fact p.Prime := ⟨CharP.char_is_prime K _⟩
  letI := ZMod.algebra K p
  letI : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  exact getUnit_test (finBasis (ZMod p) K) m

end QIso.FieldRoot

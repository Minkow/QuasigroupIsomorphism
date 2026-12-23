import Quasigroup.ConcentrateCompare
import Quasigroup.IntegerTrial

/-! On every accepted piece the adaptive bounded search reaches the equivariant center within 5d+1 steps. This holds even when the name comes from a false target prefix. -/
noncomputable section
set_option autoImplicit false
open scoped Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {S : Finset X} {T : Finset Y} {e : X ≃+ Y}
  (c : Energy.carries e.toEquiv S T) (U : AddSubgroup X)
variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {p W g d k a : ℕ} {η ζ : ℝ}
open Forecast
variable (A : Finset X)
variable {x : X}
open Middle
variable (u : accept A k x = true)
variable [Fact p.Prime] [Module (ZMod p) X] (h : Extent X p W d)
variable (v : 1 ≤ k)

def trials (C : Finset X) [Nonempty C] (W i : ℕ) : Law.State X :=
  ((Law.uniform C).advance (fun x : C => x.val) W)^[i] (⊥,1)

def probes (C : Finset X) [Nonempty C] (W i : ℕ) :=
  let s := trials C W i
  (bounded s.1 (s.2+W)).card

variable {C : Finset X} [Nonempty C]

include h in
omit [DecidableEq X] in
theorem compute :
    (trials C W (5*d+1)).1 = center C ∧
    ∀ i, ∃ n : ℕ, probes C W i ≤ 2^(d*n) ∧
      (n:ℝ) ≤ 1+4*objective C (center C)+W := by
  let f (x : C) := x.val
  have b := (as_law _).mp (canonical (nonempty_coe_sort.mp (inferInstance : Nonempty C)))
  have y (a : X) : p • a = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
  refine ⟨(Law.uniform C).finish f y W h.prime b _ ?_,?_⟩
  · push_cast
    linarith [h.log_order]
  intro i
  obtain ⟨q,r⟩ := (Law.uniform C).trials_bound f y W h.prime b i
  refine ⟨(trials C W i).2+W,q.trans ?_,?_⟩
  · rw [pow_mul]
    exact Nat.pow_le_pow_left h.order _
  rw [scores,value_eq _ Subtype.val_injective]
  exact r

def probeCap (W k : ℕ) := 1+4*penalty W k+W

include h u v in
theorem fixed :
    letI := nonempty_coe_sort.mpr (positive A u)
    (trials (slice A k x) W (5*d+1)).1 = pointed A k x ∧
      ∀ i, probes (slice A k x) W i ≤ 2^(d*probeCap W k) := by
  letI := nonempty_coe_sort.mpr (positive A u)
  obtain ⟨a,b⟩ := compute (C := slice A k x) h
  refine ⟨by rw [a,pointed,if_pos u],?_⟩
  intro i
  obtain ⟨n,s,y⟩ := b i
  have j : n ≤ probeCap W k := by
    apply Nat.cast_le (α := ℝ) |>.mp
    unfold probeCap
    push_cast
    have t := (distance A u h v).2
    push_cast at t
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact s.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ j))

end QIso.Concentration


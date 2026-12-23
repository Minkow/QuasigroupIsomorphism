import Quasigroup.EntryTrace

/-! A diagonal entry can be moved and conjugated modulo the
given invariant subgroup. Averaging the congruence over entries
and coordinates removes exactly the central trace. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Coefficient
open Matrix
universe u v w
variable {K : Type u} [Field K] {E : Type v} [Ring E]
    {N : Type w} [Fintype N] [DecidableEq N]
    {U : AddSubgroup (Matrix N N E)} {ρ : K →+* E} {i j k l m : N} {x : E}

variable {p : ℕ} [Fact p.Prime]

namespace Closed
variable (h : Closed ρ U) (big : 5 ≤ Fintype.card N) (t : x ∈ entries U)
include h big t

theorem rotate (ij : i ≠ j) (g : Kˣ) :
    single i i x - single j j ((conjugate ρ).move g x) ∈ U := by
  have u := h.right_mem big t (↑g⁻¹)
  have r := h j i ij.symm g _ (u i j ij)
  rw [diff,single_mul_single_same,single_mul_single_same,single_mul_single_same] at r
  have a := h.right_mem big (h.left_mem big u g) g
  have d := U.add_mem r (a j i ij.symm)
  rw [sub_add_cancel,mul_assoc x,← map_mul,Units.inv_mul,map_one,mul_one,←mul_assoc] at d
  rw [conjugate_eq]
  simpa only [neg_sub] using U.neg_mem d

theorem transport (i j : N) (g : Kˣ) :
    single i i x - single j j ((conjugate ρ).move g x) ∈ U := by
  by_cases e : i = j
  · subst j
    obtain ⟨k,n,_,_,_⟩ := pick4 big i i i i
    have f := h.rotate big t n.symm 1
    rw [Motion.one] at f
    simpa only [sub_add_sub_cancel] using U.add_mem f (h.rotate big t n g)
  exact h.rotate big t e g

variable [Fintype K] [CharP K p] [Module (ZMod p) E]

theorem compare (p : ℕ) [Fact p.Prime] [CharP K p] [Module (ZMod p) E] (i j : N) :
    single i i x - single j j (average ρ p x) ∈ U := by
  have e := mean_mem (p := p) U (fun g => h.transport big t i j g)
  let s : E →+ Matrix N N E := singleAddMonoidHom j j
  change mean p (fun g => single i i x - s ((conjugate ρ).move g x)) ∈ U at e
  rw [sub_mean (fun _ => single i i x) (fun g => s ((conjugate ρ).move g x)),
    const_mean (good_units p K),← map_mean] at e
  exact e

theorem remove_scalar (rank : ¬ p ∣ Nat.card N) (i : N) :
    single i i x - centralTrace ρ p (single i i x) ∈ U := by
  have e := mean_mem (p := p) U (fun j => h.compare big t p i j)
  rw [sub_mean (fun _ => single i i x) (fun j => single j j (average ρ p x)),
    const_mean rank,mean,sum_diagonal] at e
  change single i i x - (Fintype.card N : ZMod p)⁻¹ •
    flat N (average ρ p (single i i x : Matrix N N E).trace) ∈ U
  rwa [trace_single_eq_same]

end Closed
end QIso.Coefficient

import Quasigroup.Masking
import Quasigroup.Subgroups
import Mathlib.GroupTheory.QuotientGroup.Finite

/-! Exact entropy of uniform subgroup noise. The observation X may be
arbitrarily distributed and its underlying sample space need not be G. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy
variable {G Ω : Type*} [AddCommGroup G] [Fintype G] [Fintype Ω]
namespace Law

def quotient (J : AddSubgroup G) (X : Ω → G) := QuotientAddGroup.mk' J ∘ X

omit [Fintype G] [Fintype Ω] in
theorem quotient_eq (J : AddSubgroup G) (X : Ω → G) (a b : Ω) :
    quotient J X a = quotient J X b ↔ X a - X b ∈ J := QuotientAddGroup.eq_iff_sub_mem

theorem fiber_one (J : AddSubgroup G) (a b : G) (x : J) :
    (∑ y : J, if a+x.val = b+y.val then (1:ℝ) else 0) =
      if a-b ∈ J then 1 else 0 := by
  by_cases h : a-b ∈ J
  · let y₀ : J := ⟨a-b+x.val,J.add_mem h x.property⟩
    have e (y : J) : a+x.val = b+y.val ↔ y₀ = y := by
      rw [← Subtype.val_inj]
      change a+x.val = b+y.val ↔ a-b+x.val = y.val
      rw [sub_add_eq_add_sub,sub_eq_iff_eq_add',add_comm b]
    simp only [e,Fintype.sum_ite_eq,if_pos h]
  · have e (y : J) : a+x.val ≠ b+y.val := by
      intro he
      apply h
      have hh : a-b = y.val-x.val := by
        rw [sub_eq_sub_iff_add_eq_add]
        rw [he,add_comm]
      rw [hh]
      exact J.sub_mem y.property x.property
    simp [e,h]

theorem coset_atom (J : AddSubgroup G) (μ : Law Ω) (X : Ω → G) (w : Ω × J) :
    (μ.prod (uniform J)).atMass (plus X Subtype.val) w =
      μ.atMass (quotient J X) w.1 / (Fintype.card J:ℝ) := by
  rw [atom,atom,Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun a _ => ?_
  simp only [plus,prod,uniform,quotient_eq]
  have e := congrArg (fun r : ℝ => r * (μ.p a * (Fintype.card J:ℝ)⁻¹))
    (fiber_one J (X w.1) (X a) w.2)
  simpa only [sum_mul,ite_mul,one_mul,zero_mul,div_eq_mul_inv] using e

theorem coset_entropy (J : AddSubgroup G) (μ : Law Ω) (X : Ω → G) :
    (μ.prod (uniform J)).ent (plus X Subtype.val) = μ.ent (quotient J X) + bits J := by
  have hc : (Fintype.card J:ℝ) ≠ 0 := by positivity
  rw [formula,formula,bits,Nat.card_eq_fintype_card,Real.logb]
  simp_rw [coset_atom,Real.log_div (μ.atom_pos _ _).ne' hc]
  rw [avg_sub,avg_const,μ.left_avg (uniform J) (fun i => Real.log (μ.atMass (quotient J X) i))]
  ring

theorem flat_ent (J : AddSubgroup G) : (uniform J).ent (fun x : J => x.val) = bits J := by
  have h (a : J) : (uniform J).atMass (fun x : J => x.val) a = (Fintype.card J:ℝ)⁻¹ := by
    rw [atom]
    simp [uniform]
  rw [formula,bits,Real.logb,Nat.card_eq_fintype_card]
  simp only [h,avg_const,Real.log_inv,neg_neg]

end Law

namespace Prob
open Law

theorem flat_entropy (J : AddSubgroup G) : (flat J).entropy = bits J :=
  (ent_of _ _).trans (flat_ent J)

theorem flat_reflect (J : AddSubgroup G) : (flat J).reflect = flat J := by
  rw [flat,reflect_of]
  apply of_eq.mpr
  intro f
  exact uniform_average (Equiv.neg J) (fun x => f x.val)

theorem coset (Y : Prob G) (J : AddSubgroup G) :
    (Y + flat J).entropy = Y.draw.ent (quotient J Y.val) + bits J := by
  have e := Law.coset_entropy J Y.draw Y.val
  rw [← ent_of,← add_of,realize_of] at e
  exact e

theorem bits_gap (Y : Prob G) (J : AddSubgroup G) :
    Y.entropy - bits J ≤ Y.draw.ent (quotient J Y.val) := by
  linarith [Y.noise (flat J),Y.coset J]

theorem distance_cost (Y : Prob G) (J : AddSubgroup G) :
    Y.distance (flat J) = Y.cost J + (Y.entropy - bits J)/2 := by
  rw [distance,cost,flat_entropy,flat_reflect]
  ring

theorem psi_eq (Y : Prob G) (J : AddSubgroup G) :
    2 * Y.distance (flat J) =
      2 * Y.draw.ent (quotient J Y.val) + bits J - Y.entropy := by
  rw [distance,flat_entropy,flat_reflect,coset]
  ring

end Prob
end QIso.Entropy

import Quasigroup.CosetLaw
import Quasigroup.Counts

/-! Sharp entropy bounds in terms of the number of values. The upper
bound includes distributions with missing atoms. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy

variable {A Ω G : Type*} [Fintype Ω]

def logValues (X : Ω → A) : ℝ := Real.logb 2 (Nat.card (Set.range X))

theorem atom_upper {p M : ℝ} (hp : 0 ≤ p) (hM : 0 < M) :
    Real.negMulLog p ≤ p * Real.log M + (M⁻¹ - p) := by
  rcases hp.eq_or_lt with e|e
  · subst p
    simp [hM.le]
  have h := Real.log_le_sub_one_of_pos (show 0 < (p*M)⁻¹ by positivity)
  rw [Real.log_inv,Real.log_mul e.ne' hM.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h e.le
  rw [mul_sub,mul_inv_rev,mul_comm M⁻¹,← mul_assoc,mul_inv_cancel₀ e.ne'] at hh
  rw [Real.negMulLog_def]
  linarith

namespace Law
variable (μ : Law Ω)

theorem ent_size [Fintype A] [Nonempty A] (X : Ω → A) :
    μ.ent X ≤ Real.logb 2 (Fintype.card A) := by
  have hM : 0 < (Fintype.card A : ℝ) := by positivity
  rw [distribution_entropy,shannon,Real.logb]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  have h := sum_le_sum (s := (univ : Finset A)) (fun a _ => atom_upper (μ.dist_nonneg X a) hM)
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_inv_cancel₀ hM.ne',dist_sum] at h
  simpa using h

theorem ent_image (X : Ω → A) : μ.ent X ≤ logValues X := by
  let Y (w : Ω) : Set.range X := ⟨X w,w,rfl⟩
  letI := Fintype.ofFinite (Set.range X)
  haveI : Nonempty (Set.range X) := μ.nonempty.map Y
  have h : μ.ent X = μ.ent Y := μ.change fun _ _ => ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  rw [h,logValues,Nat.card_eq_fintype_card]
  exact μ.ent_size Y

theorem less_values (X : Ω → A) (s : Set A) [Finite s] (hs : ∀ w, X w ∈ s) :
    μ.ent X ≤ Real.logb 2 (Nat.card s) := by
  let F (w : Ω) : s := ⟨X w,hs w⟩
  letI := Fintype.ofFinite s
  haveI : Nonempty s := μ.nonempty.map F
  have h : μ.ent X = μ.ent F := μ.change fun _ _ => ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  rw [h,Nat.card_eq_fintype_card]
  exact μ.ent_size F

theorem full_entropy [Nonempty Ω] (X : Ω → A) (hx : Function.Injective X) :
    (uniform Ω).ent X = Real.logb 2 (Fintype.card Ω) := by
  have h (a : Ω) : (uniform Ω).atMass X a = (Fintype.card Ω:ℝ)⁻¹ := by
    simp [atom,hx.eq_iff,uniform]
  rw [formula, Real.logb]
  simp only [h,avg_const,Real.log_inv,neg_neg]

variable [AddCommGroup G]

omit [Fintype Ω] in
theorem ker_eq (J : AddSubgroup G) (X : Ω → G) :
    Setoid.ker (quotient J X) = label X J :=
  Setoid.ext (fun _ _ => quotient_eq _ _ _ _)

theorem objective_eq (J : AddSubgroup G) (X : Ω → G) :
    psi μ.p X (μ.ent X) J = 2*μ.ent (quotient J X) + bits J - μ.ent X := by
  unfold psi ent
  rw [ker_eq]

theorem uniform_ker [Nonempty Ω] (X : Ω → G) (J : AddSubgroup G) :
    (uniform Ω).ent (quotient J X) = H Entropy.uniform (label X J) := by
  rw [ent,ker_eq]
  have e : (uniform Ω).p = Entropy.uniform := by
    funext x; simp [uniform,Entropy.uniform]
  rw [e]

theorem dR_bound [Nonempty Ω] (X : Ω → G) (hx : Function.Injective X) :
    (uniform Ω).dR (uniform Ω) X X ≤ logValues (minus X X) - Real.logb 2 (Fintype.card Ω) := by
  rw [dR,full_entropy X hx]
  linarith [((uniform Ω).prod (uniform Ω)).ent_image (minus X X)]

variable [Fintype G]

theorem cost_eq (X : Ω → G) (J : AddSubgroup G) :
    (Prob.ofVar μ X).cost J = μ.ent (quotient J X) + bits J - μ.ent X := by
  rw [Prob.cost, Prob.flat, Prob.add_of, Prob.ent_of, Prob.ent_of, coset_entropy]

theorem dist_eq_objective (J : AddSubgroup G) (X : Ω → G) :
    2*(Prob.ofVar μ X).distance (Prob.flat J) = psi μ.p X (μ.ent X) J := by
  rw [objective_eq,Prob.distance_cost,cost_eq,Prob.ent_of]
  ring

theorem order_and_labels (X : Ω → G) (J : AddSubgroup G) :
    let r := psi μ.p X (μ.ent X) J
    |bits J - μ.ent X| ≤ r ∧ μ.ent (quotient J X) ≤ r ∧ (Prob.ofVar μ X).cost J ≤ r := by
  have h := (Prob.ofVar μ X).cost_nonneg J
  rw [cost_eq] at h
  rw [objective_eq]
  have he := μ.ent_nonneg (quotient J X)
  dsimp only
  rw [cost_eq,abs_le]
  constructor <;> constructor <;> linarith

end Law
end QIso.Entropy

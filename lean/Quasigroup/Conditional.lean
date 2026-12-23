import Quasigroup.Independence

/-! Conditioning on occupied atoms. The support varies with the observation.
There is no division by a probability-zero event. -/
namespace QIso.Entropy.Law
open Finset
open scoped Classical
noncomputable section
variable {Ω Δ A B : Type*} [Fintype Ω] [Fintype Δ] (μ : Law Ω) (ν : Law Δ)

abbrev Block (Z : Ω → A) (a : Ω) := {x : Ω // Z a = Z x}

instance (priority := 1100) fintypeBlock (Z : Ω → A) (a : Ω) : Fintype (Block Z a) :=
  Subtype.fintype _

theorem block_sum (Z : Ω → A) (a : Ω) (f : Ω → ℝ) :
    (∑ x : Block Z a, f x.val) = ∑ x, if Z a = Z x then f x else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (fun x => by simp) f).symm

def given (Z : Ω → A) (a : Ω) : Law (Block Z a) where
  p x := μ.p x.val / μ.atMass Z a
  pos x := div_pos (μ.pos _) (μ.atom_pos _ _)
  total := by
    rw [← sum_div,block_sum, ← atom]
    exact div_self (μ.atom_pos _ _).ne'

theorem block_eq (Z : Ω → A) {a x : Ω} (h : Z a = Z x) :
    μ.atMass Z a = μ.atMass Z x := mass_eq _ _ h

theorem given_avg (Z : Ω → A) (a : Ω) (f : Ω → ℝ) :
    (μ.given Z a).avg (fun x => f x.val) =
      ∑ x, if Z a = Z x then μ.p x * f x / μ.atMass Z x else 0 := by
  rw [← block_sum]
  refine sum_congr rfl fun x _ => ?_
  change μ.p x / μ.atMass Z a * f x = μ.p x * f x / μ.atMass Z x
  rw [μ.block_eq Z x.property,div_mul_eq_mul_div]

theorem tower (Z : Ω → A) (f : Ω → ℝ) :
    μ.avg (fun a => (μ.given Z a).avg (fun x => f x.val)) = μ.avg f := by
  simp_rw [μ.given_avg Z _ f]
  simp only [avg, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = (∑ a, if Z x = Z a then μ.p a else 0) * (μ.p x * f x / μ.atMass Z x) := by
      rw [sum_mul]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : Z x = Z a
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h),zero_mul,mul_zero]
    _ = _ := by rw [← atom, mul_div_cancel₀ _ (μ.atom_pos _ _).ne']

theorem conditional_mass (X : Ω → B) (Z : Ω → A) (a : Ω) (t : Block Z a) :
    (μ.given Z a).atMass (fun x => X x.val) t =
      μ.atMass (fun x => (X x,Z x)) t / μ.atMass Z t := by
  rw [atom,atom,← μ.block_eq Z t.property,sum_div]
  calc
    _ = ∑ x : Block Z a, (if X t = X x then μ.p x else 0) / μ.atMass Z a := by
      refine sum_congr rfl fun x _ => ?_
      simp only [given, ite_div, zero_div]
    _ = _ := by
      rw [block_sum Z a (fun x => (if X t = X x then μ.p x else 0) / μ.atMass Z a)]
      refine sum_congr rfl fun x _ => ?_
      simp only [Prod.mk.injEq, ← t.property, ite_div, zero_div, ← ite_and, and_comm]

theorem cond_avg (X : Ω → B) (Z : Ω → A) :
    μ.cond X Z = μ.avg (fun a => (μ.given Z a).ent (fun x => X x.val)) := by
  let h (x : Ω) := Real.log (μ.atMass (fun y => (X y,Z y)) x) - Real.log (μ.atMass Z x)
  let c := -(Real.log 2)⁻¹
  have he (a : Ω) : (μ.given Z a).ent (fun x => X x.val) =
      c * (μ.given Z a).avg (fun x => h x.val) := by
    have hw (t : Block Z a) : Real.log ((μ.given Z a).atMass (fun x => X x.val) t) = h t := by
      rw [conditional_mass, Real.log_div (μ.atom_pos _ _).ne' (μ.atom_pos _ _).ne']
    rw [formula]
    simp only [hw,c]
    ring
  simp only [he,avg_mul,tower]
  unfold h c cond joint
  rw [formula, formula, avg_sub]
  ring

/-- Conditioning two independent rows on their own observations leaves
a product of the two conditional laws. -/
def splitBlock (Z : Ω → A) (T : Δ → B) (a : Ω) (b : Δ) :
    Block Z a × Block T b ≃ Block (fun w : Ω × Δ => (Z w.1,T w.2)) (a,b) where
  toFun t := ⟨(t.1.val,t.2.val),Prod.ext t.1.property t.2.property⟩
  invFun t := (⟨t.val.1,congrArg Prod.fst t.property⟩, ⟨t.val.2,congrArg Prod.snd t.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem split_p (Z : Ω → A) (T : Δ → B) (a : Ω) (b : Δ) (t : Block Z a × Block T b) :
    ((μ.given Z a).prod (ν.given T b)).p t =
      ((μ.prod ν).given (fun w => (Z w.1,T w.2)) (a,b)).p (splitBlock Z T a b t) := by
  change μ.p t.1 / μ.atMass Z a * (ν.p t.2 / ν.atMass T b) =
    μ.p t.1 * ν.p t.2 / (μ.prod ν).atMass (fun w => (Z w.1,T w.2)) (a,b)
  rw [at_pair, div_mul_div_comm]

theorem product_cond {C : Type*} (X : Ω × Δ → C) (Z : Ω → A) (T : Δ → B) :
    (μ.prod ν).cond X (fun w => (Z w.1,T w.2)) =
    (μ.prod ν).avg (fun w => ((μ.given Z w.1).prod (ν.given T w.2)).ent
      (fun u => X (u.1.val,u.2.val))) := by
  rw [cond_avg]
  refine (μ.prod ν).avg_congr fun ⟨a,b⟩ => ?_
  symm
  exact relabel _ _ (splitBlock Z T a b) (μ.split_p ν Z T a b) (fun _ _ => Iff.rfl)

end
end QIso.Entropy.Law

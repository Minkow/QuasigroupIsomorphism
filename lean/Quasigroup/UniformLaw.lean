import Quasigroup.IidSum

/-! Uniform measures, images of surjections, and random mixtures.
A pushed-forward uniform law is used only for actual homomorphisms. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace QIso.Entropy.Law
variable {Ω Δ Λ A B : Type*} [Fintype Ω] [Fintype Δ] [Fintype Λ] [Fintype A] [Fintype B]
  (μ : Law Ω) (ν : Law Δ) (τ : Law Λ)

def uniform (A : Type*) [Fintype A] [Nonempty A] : Law A where
  p _ := (Fintype.card A : ℝ)⁻¹
  pos _ := by positivity
  total := by simp [Fintype.card_ne_zero]

theorem avg_swap (f : Ω → Δ → ℝ) :
    μ.avg (fun a => ν.avg (f a)) = ν.avg (fun b => μ.avg (fun a => f a b)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_last (f : Ω × (Δ × Λ) → ℝ) :
    (μ.prod (ν.prod τ)).avg f =
      τ.avg (fun c => (μ.prod ν).avg (fun w => f (w.1,w.2,c))) := by
  rw [avg_prod]
  simp_rw [avg_prod]
  rw [← avg_swap μ τ (fun a c => ν.avg fun b => f (a,b,c))]
  exact μ.avg_congr fun a => ν.avg_swap τ (fun b c => f (a,b,c))

theorem mass_first (a : Ω) (b : Δ) : (μ.prod ν).atMass Prod.fst (a,b) = μ.p a := by
  simp [atom,Fintype.sum_prod_type,prod, ← mul_sum, ν.total]

def firstEquiv (a : Ω) (b : Δ) : Δ ≃ Block Prod.fst (a,b) where
  toFun i := ⟨(a,i),rfl⟩
  invFun i := i.val.2
  left_inv _ := rfl
  right_inv i := Subtype.ext (Prod.ext i.property rfl)

omit [Fintype A] in
theorem cond_first (F : Ω × Δ → A) :
    (μ.prod ν).cond F Prod.fst = μ.avg (fun a => ν.ent (fun b => F (a,b))) := by
  rw [cond_avg, ← μ.left_avg ν (fun a => ν.ent fun b => F (a,b))]
  refine (μ.prod ν).avg_congr fun ⟨a,b⟩ => ?_
  symm
  refine ν.relabel _ (firstEquiv a b) ?_ (fun _ _ => Iff.rfl)
  intro i
  change ν.p i = μ.p a * ν.p i / (μ.prod ν).atMass Prod.fst (a,b)
  rw [mass_first, mul_div_cancel_left₀ _ (μ.pos a).ne']

omit [Fintype A] in
theorem entropy_mixture (F : Ω × Δ → A) :
    μ.avg (fun a => ν.ent (fun b => F (a,b))) ≤ (μ.prod ν).ent F :=
  (μ.cond_first ν F).symm.le.trans ((μ.prod ν).cond_bounds _ _).2

theorem uniform_average [Nonempty A] (e : A ≃ A) (f : A → ℝ) :
    (uniform A).avg (fun i => f (e i)) = (uniform A).avg f :=
  average_equiv _ _ e (fun _ => rfl) f

variable [AddCommGroup A] [AddCommGroup B]

theorem translated (x : A) (f : A → ℝ) :
    (uniform A).avg (fun i => f (x+i)) = (uniform A).avg f :=
  uniform_average (Equiv.addLeft x) _

theorem uniform_image (φ : A →+ B) (hf : Function.Surjective φ) :
    (uniform A).Same (uniform B) φ id := by
  intro f
  have h (b : B) : (uniform A).avg (fun a => f (φ a+b)) =
      (uniform A).avg (fun a => f (φ a)) := by
    obtain ⟨x,rfl⟩ := hf b
    simpa [map_add,add_comm] using translated x (fun a => f (φ a))
  have e := (uniform A).avg_swap (uniform B) (fun a b => f (φ a + b))
  simp only [translated,h,avg_const] at e
  exact e.symm

end QIso.Entropy.Law

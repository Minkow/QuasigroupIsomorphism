import Quasigroup.Rows
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-! Finite products of independent samples. Each coordinate may have
a different observation function. -/
namespace QIso.Entropy.Law
open Finset
open scoped Classical
noncomputable section
variable {Ω G A : Type*} [Fintype Ω] (μ : Law Ω)

def iid (I : Type*) [Fintype I] [DecidableEq I] : Law (I → Ω) where
  p w := ∏ i, μ.p (w i)
  pos w := prod_pos fun _ _ => μ.pos _
  total := by
    rw [← Fintype.prod_sum (κ := fun _ : I => Ω) (fun _ x => μ.p x)]
    simp [μ.total]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem avg_tensor (f : I → Ω → ℝ) :
    (μ.iid I).avg (fun w => ∏ i, f i (w i)) = ∏ i, μ.avg (f i) := by
  rw [avg]
  simp only [iid,← prod_mul_distrib,avg]
  exact (Fintype.prod_sum (κ := fun _ : I => Ω) (fun i x => μ.p x * f i x)).symm

theorem marginal (i : I) (f : Ω → ℝ) :
    (μ.iid I).avg (fun w => f (w i)) = μ.avg f := by
  let q (j : I) (x : Ω) := if i = j then f x else 1
  have he (w : I → Ω) : f (w i) = ∏ j, q j (w j) :=
    (Fintype.prod_ite_eq i (fun j => f (w j))).symm
  have ht (j : I) : μ.avg (q j) = if i = j then μ.avg f else 1 := by
    by_cases h : i = j <;> simp [q,h]
  rw [(μ.iid I).avg_congr he, avg_tensor]
  simp only [ht, Fintype.prod_ite_eq]

theorem ent_pull {Γ : Type*} [Fintype Γ] (ν : Law Γ) (e : Γ → Ω)
    (he : ∀ f : Ω → ℝ, ν.avg (fun w => f (e w)) = μ.avg f) (X : Ω → A) :
    ν.ent (fun w => X (e w)) = μ.ent X := by
  have h (w : Γ) : ν.atMass (fun t => X (e t)) w = μ.atMass X (e w) := by
    simpa [avg,atom,mul_ite] using he (fun x => if X (e w) = X x then 1 else 0)
  rw [formula,formula]
  simp only [h]
  rw [he (fun x => Real.log (μ.atMass X x))]

theorem marginal_ent (i : I) (X : Ω → A) :
    (μ.iid I).ent (fun w => X (w i)) = μ.ent X :=
  μ.ent_pull (μ.iid I) (fun w => w i) (μ.marginal i) X

theorem mass_vector (X : I → Ω → A) (w : I → Ω) :
    (μ.iid I).atMass (fun v i => X i (v i)) w =
      ∏ i, μ.atMass (X i) (w i) := by
  simp only [atom, iid]
  rw [Fintype.prod_sum (κ := fun _ : I => Ω) (fun i x => if X i (w i) = X i x then μ.p x else 0)]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_ite_zero]
  simp [funext_iff]

theorem vector_ent (X : I → Ω → A) :
    (μ.iid I).ent (fun v i => X i (v i)) = ∑ i, μ.ent (X i) := by
  have ht (w : I → Ω) :
      Real.log ((μ.iid I).atMass (fun v i => X i (v i)) w) =
      ∑ i, Real.log (μ.atMass (X i) (w i)) := by
    rw [mass_vector,Real.log_prod _ _ (fun _ _ => (μ.atom_pos _ _).ne')]
  rw [formula]
  simp_rw [ht]
  rw [avg_sum, ← sum_neg_distrib, sum_div]
  exact sum_congr rfl fun i _ => by
    rw [formula, μ.marginal i (fun x => Real.log (μ.atMass (X i) x))]

variable [AddCommGroup G]

def entry (n : ℕ) (X : ℕ → Ω → G) (i : ℕ) (w : Fin n → Ω) :=
  if h : i < n then X i (w ⟨i,h⟩) else 0

theorem entry_ent (n : ℕ) (X : ℕ → Ω → G) (i : ℕ) (hi : i < n) :
    (μ.iid (Fin n)).ent (entry n X i) = μ.ent (X i) := by
  have he : entry n X i = fun w => X i (w ⟨i,hi⟩) := by funext w; simp [entry,hi]
  rw [he,marginal_ent]

theorem row_entropy (n : ℕ) (X : ℕ → Ω → G) :
    (μ.iid (Fin n)).ent (history (entry n X) n) = ∑ i ∈ range n, μ.ent (X i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => μ.ent (X i)), ← μ.vector_ent (fun i : Fin n => X i)]
  refine (μ.iid (Fin n)).change fun a b => ?_
  rw [history_eq,funext_iff]
  exact ⟨fun h i => by simpa [entry,i.isLt] using h i i.isLt,
    fun h i hi => by simpa [entry,hi] using h ⟨i,hi⟩⟩

end
end QIso.Entropy.Law

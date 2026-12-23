import Quasigroup.Projection
import Quasigroup.Chain

/-! Projection through alternating rows. The last column is determined,
so the minimization inequality is only invoked t times for t+1 columns. -/
namespace QIso.Entropy.Law
open Finset
open scoped Classical
noncomputable section
variable {Ω Δ Λ G : Type*} [Fintype Ω] [Fintype Δ] [Fintype Λ] [AddCommGroup G]
    (μ : Law Ω) (ν : Law Δ) (τ : Law Λ)

def cols (X : ℕ → Ω → G) (Y : ℕ → Δ → G) (i : ℕ) := plus (X i) (Y i)

omit [Fintype Ω] [Fintype Δ] in
theorem column_total (X : ℕ → Ω → G) (Y : ℕ → Δ → G) (n : ℕ) :
    totalAt (cols X Y) n = plus (totalAt X n) (totalAt Y n) := by
  funext w
  simp [totalAt,cols,plus,sum_add_distrib]

omit [Fintype Ω] [Fintype Δ] in
theorem row_determines (X : ℕ → Ω → G) (Y : ℕ → Δ → G) (n i : ℕ) :
    Determines (fun w : Ω × Δ => (observed X n i w.1, observed Y n i w.2))
      (observed (cols X Y) n i) := by
  intro a b he
  simp only [observed, Prod.mk.injEq, history_eq] at he ⊢
  rw [column_total]
  exact ⟨congrArg₂ (·+·) he.1.1 he.2.1,
    fun j hj => congrArg₂ (·+·) (he.1.2 _ hj) (he.2.2 _ hj)⟩

/-- The entropy identities in hrows express independent columns within
each row. The upper estimate needs only subadditivity of the column sums. -/
theorem projection (X : ℕ → Ω → G) (Y : ℕ → Δ → G) (N : Λ → G)
    (s t : ℕ → Bool) (l : ℕ) {h k β : ℝ} (hb : 0 ≤ β)
    (hxy : ∀ i < l+1, μ.ent (X i) + ν.ent (Y i) = 2*h)
    (hq : ∀ i < l+1, (μ.prod ν).ent (cols X Y i) = h+k)
    (hrows : μ.ent (history X (l+1)) + ν.ent (history Y (l+1)) = ((l:ℝ)+1)*(2*h))
    (hmin : ∀ i < l, ∀ a b, μ.score ν τ (X i) (Y i) N (s i) (t i) β ≤
      (μ.given (observed X (l+1) i) a).score (ν.given (observed Y (l+1) i) b) τ
        (fun u => X i u.val) (fun v => Y i v.val) N (s i) (t i) β) :
    (μ.prod ν).ent (plus (totalAt X (l+1)) (totalAt Y (l+1))) ≤
      h + k + (1+β) * ((μ.ent (totalAt X (l+1)) + ν.ent (totalAt Y (l+1)))/2-h) := by
  let Q := cols X Y
  let U i := μ.cond (X i) (observed X (l+1) i)
  let V i := ν.cond (Y i) (observed Y (l+1) i)
  have hcol (i : ℕ) (hi : i ∈ range l) :
      (h+k) - ((1+β)/2) * (2*h-(U i+V i)) ≤
        (μ.prod ν).cond (Q i) (observed Q (l+1) i) := by
    have hi' := mem_range.mp hi
    have hm := μ.column ν τ (X i) (Y i) N (s i) (t i) _ _ hb (hmin i hi')
    rw [hxy i (by omega), show plus (X i) (Y i) = cols X Y i from rfl, hq i (by omega)] at hm
    refine le_trans ?_ (hm.trans ((μ.prod ν).cond_decreases (Q i) (row_determines X Y _ i)))
    unfold U V
    exact le_of_eq (by ring)
  have hs := sum_le_sum hcol
  unfold U V at hs
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    μ.last_column, ν.last_column, (μ.prod ν).last_column] at hs
  have hu := (μ.prod ν).history_le Q (l+1)
  have hs' := sum_congr (s₁ := range (l+1)) rfl (fun i hi => hq i (mem_range.mp hi))
  unfold Q at hs hu
  rw [hs'] at hu
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,column_total] at hu hs
  have he := congrArg (fun a : ℝ => (1+β)/2 * a) hrows
  dsimp at he
  linarith

end
end QIso.Entropy.Law

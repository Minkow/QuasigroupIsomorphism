import Quasigroup.SparseOffsets

/-! If a residual affine graph is close in rank to a center, every possible offset from that center is rare in the original relation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Sparse
open Energy Finset Fourier
universe u v w t
variable {A : Type u} [AddCommGroup A] [Fintype A] {B : Type v} [AddCommGroup B] [Fintype B]
  (R : A → Finset B)
variable (M : Finset (A →+ B)) (τ : ℝ)

variable (L U : A →+ B) (b : B)
def graphRows := (pairs R).filter (fun z => shift L z = b)
def rangeSize := num (univ.image (L-U))

def Listed (κ D : ℝ) :=
  ∀ L b, κ * Fintype.card A ≤ freq (pairs R) (shift L) b →
    ∃ U ∈ M, rangeSize L U ≤ D

theorem range_count :
    num ((graphRows R L b).image (shift U)) ≤ rangeSize L U := by
  let T := univ.image (L-U)
  apply le_trans _ (num_image (fun z => z+b) T)
  apply num_mono
  intro y e
  obtain ⟨⟨x,y⟩,v,rfl⟩ := mem_image.mp e
  have h : y-L x = b := (mem_filter.mp v).2
  refine mem_image.mpr ⟨(L-U) x, mem_image_of_mem _ (mem_univ _),?_⟩
  change (L-U) x+b = y-U x
  rw [AddMonoidHom.sub_apply,← h]
  abel

theorem rare_hits (v : U ∈ M) (p : 0 ≤ τ) :
    freq (pairs (residual R M τ)) (shift L) b ≤ rangeSize L U * (τ*Fintype.card A) := by
  let S := graphRows (residual R M τ) L b
  have j : S ⊆ pairs R := (filter_subset _ _).trans (included R (inc R M τ))
  have a (z) (e : z ∈ S.image (shift U)) : freq S (shift U) z ≤ τ*Fintype.card A := by
    obtain ⟨⟨x,y⟩,w,rfl⟩ := mem_image.mp e
    have k : shift U (x,y) ∉ frequent R τ U :=
      (mem_filter.mp ((mem (residual R M τ) x y).mp (mem_filter.mp w).1)).2 U v
    rw [popular_iff] at k
    exact (freq_on _ _ j _).trans (le_of_not_ge k)
  refine (rare S (shift U) _ (fun _ t => mem_image_of_mem _ t) a).trans ?_
  exact mul_le_mul_of_nonneg_right (range_count _ _ _ _) (mul_nonneg p (Nat.cast_nonneg _))

theorem misses {κ D : ℝ} (v : Listed R M κ D) (p : 0 ≤ τ) (slack : D*τ < κ) :
    freq (pairs (residual R M τ)) (shift L) b < κ * Fintype.card A := by
  by_contra! a
  have j := included R (inc R M τ)
  obtain ⟨U,w,e⟩ := v L b (a.trans (freq_on _ _ j _))
  have h := (rare_hits R M τ L U b w p).trans
    (mul_le_mul_of_nonneg_right e (mul_nonneg p (Nat.cast_nonneg _)))
  rw [← mul_assoc] at h
  exact (mul_lt_mul_of_pos_right slack (Nat.cast_pos.mpr Fintype.card_pos)).not_ge (a.trans h)

end QIso.Sparse


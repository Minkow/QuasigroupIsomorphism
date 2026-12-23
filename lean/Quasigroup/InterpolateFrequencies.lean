import Quasigroup.InterpolateSlopes
import Quasigroup.SparseNearby

/-! Connect the finite enumeration to the real frequency convention used for the residual relation. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
variable {R : X → Finset Y} {b : ℕ} {xs : List X}

omit [DecidableEq X] in
theorem frequency (R : X → Finset Y) (L : X →+ Y) (c : Y) :
    ((winning R (fun x => L x+c)).card : ℝ) =
      Energy.freq (Sparse.pairs R) (Energy.shift L) c := by
  classical
  have change_dec : Energy.freq (Sparse.pairs R) (Energy.shift L) c =
      (((Sparse.pairs R).filter (fun p => Energy.shift L p = c)).card : ℝ) := by
    unfold Energy.freq Energy.num
    congr 3
  rw [change_dec]
  apply congrArg (Nat.cast : ℕ → ℝ)
  refine card_bij (fun x _ => (x,L x+c)) ?_ (fun _ _ _ _ e => congrArg Prod.fst e) ?_
  · intro x hx
    refine mem_filter.mpr ⟨(Sparse.mem R _ _).mpr ((win_iff _ _ _).mp hx),?_⟩
    change L x+c-L x = c
    abel
  rintro ⟨x,y⟩ e
  obtain ⟨m,h⟩ := mem_filter.mp e
  have eq : y = L x+c := by
    change y-L x = c at h
    rw [eq_add_of_sub_eq h,add_comm]
  subst y
  exact ⟨x,(win_iff _ _ _).mpr ((Sparse.mem R _ _).mp m),rfl⟩

theorem qualifying (hb : 0 < b) (full : ∀ x, x ∈ xs) (L : X →+ Y) :
    L ∈ slopes b xs R ↔
    ∃ c, (b:ℝ)⁻¹ * Fintype.card X ≤ Energy.freq (Sparse.pairs R) (Energy.shift L) c := by
  rw [slope_iff full]
  apply exists_congr
  intro c
  rw [← frequency,inv_mul_le_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Iff.rfl

theorem centers {M : Finset (X →+ Y)} {D κ : ℝ}
    (hb : 0 < b) (full : ∀ x, x ∈ xs) (rate : (b:ℝ)⁻¹ ≤ κ)
    (net : ∀ L ∈ slopes b xs R, ∃ U ∈ M, Sparse.rangeSize L U ≤ D) :
    Sparse.Listed R M κ D := by
  intro L c h
  exact net L ((qualifying hb full L).mpr ⟨c,
    (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg _)).trans h⟩)

omit [DecidableEq Y] [DecidableEq X] [Fintype Y] in
theorem zero_radius (L : X →+ Y) : Sparse.rangeSize L L ≤ 1 := by
  classical
  simp only [Sparse.rangeSize,sub_self,Energy.num,Nat.cast_le_one]
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := mem_image.mp hx
  obtain ⟨_,_,rfl⟩ := mem_image.mp hy
  rfl

theorem all_centers (hb : 0 < b) (full : ∀ x, x ∈ xs) :
    Sparse.Listed R (slopes b xs R) (b:ℝ)⁻¹ 1 := by
  apply centers hb full le_rfl
  intro L hL
  exact ⟨L,hL,zero_radius _⟩

end QIso.Interpolate


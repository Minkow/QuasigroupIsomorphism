import Quasigroup.SteinbergChart

/-! When the exposed coefficient is nonzero, transfer the other entries, pivot on it, and absorb the two residual factors into the stabilizer. This case involves no division by the new entry after a row operation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Steinberg
open Matrix (SpecialLinearGroup)
open Subgroup BlockTest Separation Separation.Extension
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {G : Type u} [Group G] {i j k l m : N} {a b c : K} {x y z : G}
set_option maxHeartbeats 440000

variable (E : Cover N K G)
open BlockTest.Standard
attribute [local instance] naturalAction
variable {s t r : Kˣ} {σ : Equiv.Perm N} {f : N → Kˣ}
variable {S T S' T' : Finset N} {d : N}
namespace Cover
variable {e : N} {de : d ≠ e}

theorem unturn (ji : j ≠ i) (t : Kˣ) :
    E.root ji t = E.root ji.symm (t:K)⁻¹ * E.turn ji t * E.root ji.symm (t:K)⁻¹ := by
  rw [E.braid ji t]
  simp only [E.neg,mul_assoc,inv_mul_cancel,mul_one,mul_inv_cancel_left]

theorem switch [Finite K] (hd : d ∈ S) (he : e ∈ S) (hi : i ∈ S) (hj : j ∈ S)
    (ji : j ≠ i) (t : Kˣ) (hy : y ∈ E.col (S.erase j) i) (hz : E.transit S de i z) :
    E.chart S de j (y * E.root ji t * z) := by
  obtain ⟨u,hu,h⟩ := E.transfer ji t t.ne_zero hy
  have m : u ∈ E.col S j := E.grid_mono (Finset.erase_subset i S) (Finset.Subset.refl _) hu
  have n := E.col_root hi ji.symm (t:K)⁻¹
  have l := E.transit_base hd hi (E.col_base hj ji ((E.col _ _).inv_mem m)) hz
  have r := E.transit_base hd hi (E.col_base hj ji n) l
  refine ⟨_,(E.col _ _).mul_mem m n,_,E.transit_turn he hi hj ji t r,?_⟩
  rw [h,MulAut.conj_apply,E.unturn ji t]
  simp only [mul_assoc]

theorem next_chart [Finite K] (hd : d ∈ S) (he : e ∈ S) (hi : i ∈ S) (hk : k ∈ S)
    (hl : l ∈ S) (kl : k ≠ l) (a : K) (hx : E.chart S de i x) :
    ∃ j ∈ S, E.chart S de j (E.root kl a * x) := by
  by_cases ki : k = i
  · subst k
    obtain ⟨u,hu,z,hz,rfl⟩ := hx
    obtain ⟨b,y,hy,rfl⟩ := E.col_split_last kl.symm hu
    by_cases hb : b = 0
    · rw [hb,E.zero,mul_one]
      exact ⟨i,hi,E.chart_zero hd hi hl kl a hy hz⟩
    exact ⟨l,hl,E.chart_off hd hl hi hl kl kl a
      (E.switch hd he hi hl kl.symm (Units.mk0 b hb) hy hz)⟩
  exact ⟨i,hi,E.chart_off hd hi hk hl ki kl a hx⟩

end Cover

end QIso.Steinberg


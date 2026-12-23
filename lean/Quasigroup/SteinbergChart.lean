import Quasigroup.SteinbergTransport
import Quasigroup.SteinbergOpposite

/-! One elimination chart for a chosen pivot. An off-pivot row operation stays in the chart. The missing-coordinate case of an opposite operation does too. -/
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

def chart (S : Finset N) {d e : N} (de : d ≠ e) (i : N) (x : G) : Prop :=
  ∃ y ∈ E.col S i, ∃ z, E.transit S de i z ∧ x = y*z

theorem col_base (hj : j ∈ S) (ji : j ≠ i) : E.col S j ≤ E.base S i :=
  E.grid_mono (Finset.Subset.refl S) (Finset.singleton_subset_iff.mpr
    (Finset.mem_erase.mpr ⟨ji,hj⟩))

theorem chart_off (hd : d ∈ S) (hi : i ∈ S) (hk : k ∈ S) (hl : l ∈ S) (ki : k ≠ i)
    (kl : k ≠ l) (a : K) (hx : E.chart S de i x) :
    E.chart S de i (E.root kl a * x) := by
  obtain ⟨y,hy,z,hz,rfl⟩ := hx
  by_cases li : l = i
  · subst l
    exact ⟨_,(E.col S i).mul_mem (E.col_root hk kl a) hy,z,hz,(mul_assoc _ _ _).symm⟩
  refine ⟨_,E.push_col hk ki kl a hy,_,E.transit_base hd hi (E.base_root hk hl li kl a) hz,?_⟩
  simp [MulAut.conj_apply,mul_assoc]

theorem chart_zero (hd : d ∈ S) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) (a : K)
    (hy : y ∈ E.col (S.erase j) i) (hz : E.transit S de i z) :
    E.chart S de i (E.root ij a * (y*z)) := by
  have h := E.off_column ((E.col _ _).inv_mem hy) (E.col_root hi ij a)
  refine ⟨y,E.grid_mono (Finset.erase_subset j S) (Finset.Subset.refl _) hy,_,
    E.transit_base hd hi (E.col_base hj ij.symm h) hz,?_⟩
  simp [mul_assoc]

end Cover

end QIso.Steinberg


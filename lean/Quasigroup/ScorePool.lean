import Quasigroup.ScoreOrigin

/-! The union of all retained tables depends only on the integer score test. Neither the first lift chosen on a symmetric form nor the order of any scan affects it. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
open Shifts
open scoped ComplexConjugate
open scoped Classical
open Predictor
variable {G : Type u} [AddCommGroup G] [Fintype G] [Module (ZMod n) G]
  (g : G → ℤ) (q : G → ZMod n)
variable {b : ℕ} {C : Type v} [Fintype C] (F : C → G → ℤ)
variable {M : AddSubgroup (Form G)}
variable (O : Origin n M)

def rowPool (b : ℕ) (B : M) :=
  if B.val = transpose B.val then (batch (O.seed B) F b).image (probe O B) else ∅

def pool (b : ℕ) := univ.biUnion (rowPool F O b)

theorem pool_size (p : 0 < b) (u : ∀ c, Small (complex (F c))) :
    (pool F O b).card ≤ Fintype.card M * (Fintype.card C * (n*b^2)) := by
  rw [← card_univ]
  apply card_biUnion_le_card_mul
  intro B _
  unfold rowPool
  split
  · exact card_image_le.trans (batch_limit _ _ p u)
  simp

theorem belongs {w : Pair n G} :
    w ∈ pool F O b ↔ w ∈ valid n M ∧ ∃ c, passes (F c) w.1 1 b = true := by
  constructor
  · intro e
    obtain ⟨B,_,z⟩ := mem_biUnion.mp e
    rw [rowPool] at z
    split at z
    next s =>
      obtain ⟨χ,i,rfl⟩ := mem_image.mp z
      exact ⟨probe_ok O B s χ,(one_bit _ _ χ).mp i⟩
    simp at z
  rintro ⟨v,c,t⟩
  let B : M := ⟨w.2,v.1⟩
  have h : Fits w := v.2
  have s : B.val = transpose B.val := h.phase.symmetric
  obtain ⟨χ,i⟩ := all_probes O B w.1 h
  refine mem_biUnion.mpr ⟨B,mem_univ _,?_⟩
  rw [rowPool,if_pos s]
  refine mem_image.mpr ⟨χ,(one_bit _ _ _).mpr ⟨c,by rwa [i]⟩,?_⟩
  rw [probe,i]

theorem sub_valid (b : ℕ) : (pool F O b : Set (Pair n G)) ⊆ valid n M :=
  fun _ i => ((belongs F O).mp i).1

theorem independent (O' : Origin n M) (b : ℕ) :
    pool F O b = pool F O' b := by
  ext w
  simp only [belongs]

theorem saves (p : 0 < b) (c : C) :
    Retains (pool F O b : Set (Pair n G)) M (complex (F c)) (1/(b:ℝ)) := by
  intro w v j
  exact (belongs F O).mpr ⟨v,c,passes_of _ _ p (by simpa only [Nat.cast_one] using j.le)⟩

end QIso.Fourier.Score


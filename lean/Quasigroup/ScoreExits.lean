import Quasigroup.ScoreReduce

/-! Two explicit finite lists of exceptional linear functions. The first consists of diagonal obstructions. The second examines only short cyclic combinations of retained tables. -/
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

def diag (n : ℕ) [NeZero n] [Module (ZMod n) G] (B : Form G) : G →+ ZMod n :=
  if e : B = transpose B then (Sym.scalar n B e).diagonal else 0

def diagonals (n : ℕ) [NeZero n] [Module (ZMod n) G] (M : AddSubgroup (Form G)) :=
  univ.image (fun B : M => diag n B.val)

theorem diag_count : (diagonals n M).card ≤ Fintype.card M :=
  card_image_le.trans_eq card_univ

omit [Fintype G] in
theorem diag_zero :
    Regular n M ↔ ∀ B : M, diag n B.val = 0 := by
  constructor
  · intro r B
    unfold diag
    split
    next s => exact (Sym.regular_iff _).mp (r _ B.property s)
    rfl
  intro h B e s
  have v := h ⟨B,e⟩
  rw [diag,dif_pos s] at v
  exact (Sym.regular_iff _).mpr v

theorem irregular (h : ¬Regular n M) :
    ∃ φ ∈ diagonals n M, φ ≠ 0 ∧ ∀ x, φ x + φ x = 0 := by
  rw [diag_zero] at h
  push_neg at h
  obtain ⟨B,t⟩ := h
  refine ⟨_,mem_image.mpr ⟨B,mem_univ _,rfl⟩,t,?_⟩
  rw [diag]
  split
  · exact Sym.twice _
  simp

def combinations (n : ℕ) [NeZero n] (M : AddSubgroup (Form G)) (Γ : Set (Pair n G)) :=
  univ.image (word (Γ := Γ) (k := slots M))

omit [Module (ZMod n) G] in
theorem entries (Γ : Set (Pair n G)) :
    (combinations n M Γ).card ≤ (1+n*Fintype.card Γ)^(slots M) := by
  exact card_image_le.trans_eq (card_univ.trans (count_words Γ (slots M)))

omit [Module (ZMod n) G] in
theorem exceptional {Γ : Set (Pair n G)} (v : ¬Clean Γ (slots M)) :
    ∃ φ : G →+ ZMod n, (φ : G → ZMod n) ∈ combinations n M Γ ∧ φ ≠ 0 := by
  unfold Clean at v
  push_neg at v
  obtain ⟨u,s,k⟩ := v
  refine ⟨AddMonoidHom.mk' _ s,mem_image.mpr ⟨u,mem_univ _,rfl⟩,fun i => k ?_⟩
  exact congrArg (fun φ : G →+ ZMod n => (φ : G → ZMod n)) i

end QIso.Fourier.Score


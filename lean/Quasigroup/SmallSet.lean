import Quasigroup.WindowRank

/-! A large-entropy law does not concentrate on a short span or a
translate of one. The bound uses the entropy of a single Boolean flag. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy
open Law
variable {Ω G : Type*} [Fintype Ω] (μ : Law Ω)

def Law.massOn (X : Ω → G) (A : Set G) := μ.avg fun a => if X a ∈ A then 1 else 0

theorem Law.split_set (X : Ω → G) (A : Set G) [Finite A] {R M : ℝ}
    (hR : Real.logb 2 (Nat.card A) ≤ R) (hM : logValues X ≤ M) :
    μ.ent X ≤ 1 + M - (M-R)*μ.massOn X A := by
  let Z (a : Ω) := decide (X a ∈ A)
  have hz : μ.ent Z ≤ 1 := by
    simpa only [Fintype.card_bool,Nat.cast_ofNat,Real.logb_self_eq_one
      (by norm_num : (1:ℝ) < 2)] using μ.ent_size Z
  have h : Determines X Z := fun a b e => by simp only [Z,e]
  have eq : μ.ent X = μ.ent Z + μ.cond X Z := by
    rw [Law.cond,μ.redundant h]
    ring
  have ht (a : Ω) : μ.onBlock X Z a ≤ M - (M-R)*(if X a ∈ A then 1 else 0) := by
    split
    · rename_i ha
      rw [mul_one,sub_sub_cancel]
      apply le_trans _ hR
      apply Law.less_values
      intro w
      have g := w.property
      simpa [Z,ha] using g
    · rw [mul_zero,sub_zero]
      exact ((μ.given Z a).less_values (fun w => X w.val) (Set.range X)
        fun _ => Set.mem_range_self _).trans hM
  have h' := μ.avg_mono ht
  rw [onBlock_avg,avg_sub,avg_const,avg_mul] at h'
  unfold Law.massOn
  linarith

theorem Law.rare (X : Ω → G) (A : Set G) [Finite A] {R M : ℝ}
    (hR : Real.logb 2 (Nat.card A) ≤ R) (hM : logValues X ≤ M)
    (spread : 8*(1+M-μ.ent X) ≤ M-R) :
    μ.massOn X A ≤ 1/8 := by
  have gap : 0 < M-R := by linarith [μ.ent_image X]
  apply le_of_mul_le_mul_left _ gap
  linarith [μ.split_set X A hR hM]

namespace Window
open Mask
variable [AddCommGroup G] [Finite G] (W : Window G) {p t : ℕ} [Fact p.Prime]

def translated (D : AddSubgroup G) (a : G) := Set.range (fun d : D => W.view (a+d.val))

omit [Fintype Ω] in
theorem translated_small (hP : ∀ x : G, p • x = 0)
    (X : Ω → G) (w : Samples Ω t) (a : G) :
    Real.logb 2 (Nat.card (W.translated (span X w) a)) ≤ (t:ℝ) * Real.logb 2 p := by
  let D := span X w
  haveI : Nonempty (W.translated D a) := ⟨⟨_,0,rfl⟩⟩
  have h : Nat.card (W.translated D a) ≤ p^t :=
    (Nat.card_le_card_of_surjective (Set.rangeFactorization (fun d : D => W.view (a+d.val)))
      Set.rangeFactorization_surjective).trans (raw_size hP X w)
  rw [← Real.logb_pow,← Nat.cast_pow]
  exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr h)

omit [Fintype Ω] [Finite G] in
theorem translate_hit {X : Ω → G} (hx : W.Fits X 1) (w : Samples Ω t)
    (hP : ∀ x : G, p • x = 0) (cap : (t+1)*2 ≤ W.radius) (a b : Ω)
    (h : W.view (X a-X b) ∈ W.values (span X w)) :
    W.view (X a) ∈ W.translated (span X w) (X b) := by
  obtain ⟨d,hd⟩ := h
  have h₁ := hx a
  have h₂ := hx b
  have h₃ := W.sub (X a) (X b)
  have h₄ := (packed_span hP hx w (by omega)).short d
  have e := (W.translate d.val (X a-X b) (X b) (by omega) (by omega) (by omega)).mpr hd
  rw [sub_add_cancel,add_comm] at e
  exact ⟨d,e⟩

theorem fresh (hP : ∀ x : G, p • x = 0) {X : Ω → G} (hx : W.Fits X 1)
    {M : ℝ} (hM : logValues (W.see X) ≤ M) (w : Samples Ω t)
    (spread : 8*(1 + M - μ.ent (W.see X)) ≤ M - (t:ℝ)*Real.logb 2 p)
    (cap : (t+1)*2 ≤ W.radius) (b : Ω) :
    μ.avg (fun a => if W.view (X a-X b) ∈ W.values (span X w) then 1 else 0) ≤ 1/8 := by
  apply le_trans _ (μ.rare (W.see X) _ (W.translated_small hP X w (X b)) hM spread)
  apply Law.avg_mono
  intro a
  split
  · rename_i ha
    exact le_of_eq (if_pos (W.translate_hit hx w hP cap a b ha)).symm
  · split <;> norm_num

end Window
end QIso.Entropy

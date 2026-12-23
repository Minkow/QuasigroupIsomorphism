import Quasigroup.DistanceRepresent
import Quasigroup.Bilinear

/-! A union bound for decoder errors. The predictions may come from unrelated lists and arbitrary dictionaries. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}
variable {Z : Type w} {l r d T : ℕ} {P Q : X → Z}
open Fourier
variable [Fintype X] {F : X → Z} {δ : ℝ}

def error (F P : X → Z) := density fun x => P x ≠ F x

omit [AddCommGroup X] in
theorem fraction (A : X → Prop) [DecidablePred A] :
    density A = (univ.filter A).card / (Fintype.card X : ℝ) := by
  rw [density_card]
  congr 3
  ext x
  simp

omit [AddCommGroup X] in
theorem triangle (F P Q : X → Z) : error P Q ≤ error F P + error F Q := by
  unfold error
  rw [fraction (fun x => Q x ≠ P x),fraction (fun x => P x ≠ F x),
    fraction (fun x => Q x ≠ F x),← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x h
  obtain ⟨_,v⟩ := mem_filter.mp h
  by_cases u : P x = F x
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by simpa [u] using v⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,u⟩)

theorem separate (sq : Squarefree n) (w : ∀ x : X, n • x = 0)
    (c : Rep n k P) (b : Rep n l Q) (e : P ≠ Q) :
    1 ≤ (n:ℝ)^(2*(k+l))*error P Q := by
  obtain ⟨x,y⟩ := Function.ne_iff.mp e
  unfold error
  rw [fraction (fun x => Q x ≠ P x),← mul_div_assoc,
    le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),one_mul]
  exact_mod_cast count sq w b c y.symm |>.trans_eq (by rw [Nat.add_comm l k])

theorem equal (sq : Squarefree n) (w : ∀ x : X, n • x = 0)
    (c : Rep n k P) (b : Rep n l Q) (v : error F P ≤ δ) (u : error F Q ≤ δ)
    (gap : (n:ℝ)^(2*(k+l))*(δ+δ) < 1) : P = Q := by
  by_contra t
  exact gap.not_ge ((separate sq w c b t).trans
    (mul_le_mul_of_nonneg_left ((triangle F P Q).trans (add_le_add v u)) (by positivity)))

omit [AddCommGroup X] in
theorem move {A : Type t} [Fintype A] {D S : A → Z}
    (e : X ≃ A) (h : ∀ x, D (e x) = F x) (v : ∀ x, S (e x) = P x) :
    error F P = error D S := by
  apply mean_equiv e
  intro x
  by_cases u : P x = F x <;> simp [v,h,u]

end QIso.Distance


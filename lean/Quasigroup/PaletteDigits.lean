import Quasigroup.PaletteObserve

/-! Constant arrays see every original color. Binary encoding thus needs only t cubed bits, avoiding a separate color scan on the original table. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Palette
open Finset Plot
universe u v w i j z
variable {s t : Shape.{u}} {B C : Block.{u}} {Y : Type v}
  {K r W l d : ℕ}
open Fourier Predictor Forecast
variable {T n : ℕ}

theorem constant_arrays (f : Cell s → Y) (t : ℕ) (p : 0 < t) :
    (observed f).card ≤ (univ.image (observe (I := Fin t) f)).card := by
  let z : Fin t := ⟨0,p⟩
  let read := fun q : Triple (Fin t) → Y => q (z,z,z)
  let S := univ.image (observe (I := Fin t) f)
  have h : observed f ⊆ S.image read := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨_,mem_image.mpr
      ⟨(fun _ => x,fun _ => 0,fun _ => 0),mem_univ _,rfl⟩,?_⟩
    simp [read,observe,cell]
  exact (card_le_card h).trans card_image_le

theorem color_order (h : Window T d) (a : 0 < W) (b : W ≤ T)
    (v : s.length ≤ T) {f : Cell s → Y} (ok : Passed W 1 (panel f (sideLen d))) :
    (observed f).card ≤ 2^(sideLen d^3) :=
  (constant_arrays f _ (side_positive h)).trans
    ((few h f b (panel_bound a v ok)) |>.le.trans_eq (by rw [Fintype.card_fin]))

theorem bit_room {η : ℝ} (h : Config T d η) :
    sideLen d^3 ≤ 2^budget d := by
  have u : sideLen d^3 ≤ cube d :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans h.window.telescope
  have a := h.window.cost
  have b := h.window.density
  have pos : 1 ≤ (d:ℝ) := by exact_mod_cast h.positive
  have c : Cluster.Paper.densityBits d ≤ d := by
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le pos
      (by norm_num : (0.04:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have v : allowance d ≤ budget d := by
    exact Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le pos
      (by norm_num : (0.000001:ℝ) ≤ 0.00004)).trans (Nat.le_ceil _))
  exact (show sideLen d^3 ≤ d+2 by omega).trans
    (h.spare.trans (Nat.pow_le_pow_right (by decide) v))

def Alphabet (f : Cell s → Y) := ↥(observed f)

instance letters (f : Cell s → Y) : Fintype (Alphabet f) :=
  inferInstanceAs (Fintype ↥(observed f))

def decode (f : Cell s → Y) (y : Alphabet f) : Y := (show ↥(observed f) from y).val

def encode (f : Cell s → Y) (y : Y) : Alphabet f :=
  if h : y ∈ observed f then ⟨y,h⟩ else ⟨f 0,mem_image_of_mem _ (mem_univ _)⟩

theorem restore (f : Cell s → Y) (x : Cell s) :
    decode f (encode f (f x)) = f x := by
  rw [encode,dif_pos (show f x ∈ observed f from mem_image_of_mem _ (mem_univ _))]
  rfl

theorem binary {f : Cell s → Y} (z : (observed f).card ≤ 2^n) :
    Nonempty (Alphabet f ↪ (Fin n → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  change Fintype.card ↥(observed f) ≤ _
  rwa [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

end QIso.Palette


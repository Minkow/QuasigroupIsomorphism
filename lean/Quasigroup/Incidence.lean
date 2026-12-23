import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Quasigroup.Chord
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Double counting with repeated witnesses and bounded decoding lists. -/
namespace QIso.Geometry
open Finset Function
variable {X Y D : Type*} [DecidableEq Y]

theorem incidence (S : Finset X) (T : Finset Y) (F : X → Finset Y)
    (hf : ∀ x ∈ S, F x ⊆ T) :
    ∑ x ∈ S, (F x).card = ∑ y ∈ T, (S.filter fun x => y ∈ F x).card := by
  calc
    _ = ∑ x ∈ S, ∑ y ∈ T, if y ∈ F x then 1 else (0:ℕ) := by
      refine sum_congr rfl fun x hx => ?_
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (hf x hx), Nat.cast_id]
    _ = _ := by rw [sum_comm]; simp

theorem double_count (S : Finset X) (T : Finset Y) (F : X → Finset Y)
    (hf : ∀ x ∈ S, F x ⊆ T) {u k v : ℕ}
    (lo : ∀ x ∈ S, u ≤ k * (F x).card)
    (hi : ∀ y ∈ T, (S.filter fun x => y ∈ F x).card ≤ v) :
    u * S.card ≤ k * (T.card * v) := by
  calc
    _ = ∑ _ ∈ S, u := by simp [mul_comm]
    _ ≤ ∑ x ∈ S, k * (F x).card := sum_le_sum lo
    _ = k * ∑ y ∈ T, (S.filter fun x => y ∈ F x).card := by
      rw [← mul_sum, incidence S T F hf]
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa using sum_le_sum (g := fun _ => v) hi)

/-- The base and the petals can consist of actual table entries. No
division by the minimal orbit size occurs in this estimate. -/
theorem petals (B U : Finset Y) (I : Finset X) (T : X → Finset Y)
    (hbase : B ⊆ U) (hlo : ∀ i ∈ I, B ⊆ T i) (hhi : ∀ i ∈ I, T i ⊆ U)
    (hd : ∀ i ∈ I, 2 * B.card ≤ (T i).card)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → T i ∩ T j ⊆ B) :
    (1+I.card) * B.card ≤ U.card := by
  let F (i : X) := T i \ B
  have hf (i : X) (hi : i ∈ I) : F i ⊆ U \ B :=
    sdiff_subset_sdiff (hhi i hi) (Subset.refl _)
  have hl (i : X) (hi : i ∈ I) : B.card ≤ 1 * (F i).card := by
    rw [one_mul, show F i = T i \ B from rfl, card_sdiff_of_subset (hlo i hi)]
    have := hd i hi
    omega
  have ho (y : Y) (_ : y ∈ U \ B) : (I.filter fun i => y ∈ F i).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    by_contra he
    exact (mem_sdiff.mp hi').2 (hdis i hi j hj he
      (mem_inter.mpr ⟨(mem_sdiff.mp hi').1,(mem_sdiff.mp hj').1⟩))
  have ht := double_count I _ F hf hl ho
  rw [one_mul,mul_one,card_sdiff_of_subset hbase, Nat.mul_comm] at ht
  rw [add_mul, one_mul]
  have := card_le_card hbase
  omega

/-- Iterating the petal inequality for a sequence of l disjoint pairs,
where b+2l+2=3l. The weak inequality here is sharp at the endpoint. -/
theorem line_growth (w : ℕ → ℕ) {l M C m : ℕ} (hl : l ≠ 0) (hm : 0 < m)
    (h0 : m ≤ w 0) (hstep : ∀ i < l, (1+M) * w i ≤ w (i+1))
    (hcap : w l ≤ C^(3*l) * m) : 1+M ≤ C^3 := by
  have hw (i : ℕ) (hi : i ≤ l) : (1+M)^i * m ≤ w i := by
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (hstep _ hi)
  apply (Nat.pow_le_pow_iff_left hl).mp
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [← pow_mul]
  exact (hw l le_rfl).trans hcap

/-- The number of distinct records can be smaller than the number of
choices. Factor D counts the lost witnesses for one fixed contributor. -/
theorem records (P : Finset X) (T : Finset Y) (W : X → Finset D) (code : X → D → Y)
    (he : ∀ x ∈ P, ∀ d ∈ W x, code x d ∈ T) {m a K D₀ F : ℕ}
    (hm : 0 < m) (hlo : ∀ x ∈ P, m^a ≤ K * (W x).card)
    (hmult : ∀ x ∈ P, ∀ y ∈ T, ((W x).filter fun d => code x d = y).card ≤ D₀)
    (hdec : ∀ y ∈ T, (P.filter fun x => y ∈ (W x).image (code x)).card ≤ F)
    (hsize : T.card ≤ m^(a+1)) :
    P.card ≤ m * (K * D₀ * F) := by
  let H (x : X) := (W x).image (code x)
  have hf (x : X) (hx : x ∈ P) : H x ⊆ T := by
    intro y hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    exact he _ hx _ hd
  have hn (x : X) (hx : x ∈ P) : m^a ≤ (K * D₀) * (H x).card := by
    refine (hlo x hx).trans ?_
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have hs : Set.MapsTo (code x) (W x) (H x) := fun d hd => mem_image_of_mem _ hd
    rw [card_eq_sum_card_fiberwise hs]
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm D₀] using
      sum_le_sum (s := H x) (g := fun _ => D₀) (fun y hy => hmult x hx y (hf x hx hy))
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hm a)
  refine (double_count P T H hf hn hdec).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right F hsize)).trans_eq ?_
  rw [pow_succ]
  ring

end QIso.Geometry

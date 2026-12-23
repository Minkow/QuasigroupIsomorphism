import Quasigroup.WindowLaw
import Mathlib.GroupTheory.PGroup

/-! A fresh observed difference increases the log order by at least log p.
Formal freedom alone is never used for the lower bound. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob Mask
variable {G Ω : Type*} [AddCommGroup G] (W : Window G)
  {p t r s : ℕ} {D E : AddSubgroup G}

def values (D : AddSubgroup G) := Set.range (fun x : D => W.view x.val)

def width (D : AddSubgroup G) : ℝ := Real.logb 2 (Nat.card (W.values D))

theorem values_mono (h : D ≤ E) : W.values D ⊆ W.values E := by
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x.val,h x.property⟩,rfl⟩

theorem raw_size [NeZero p] (hP : ∀ x : G, p • x = 0)
    (X : Ω → G) (w : Samples Ω t) : Nat.card (span X w) ≤ p^t := by
  let f := combine hP (diff X w)
  have eq : f.range = span X w := combine_range hP _
  rw [← eq]
  have h := Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  simpa only [Nat.card_fun,Nat.card_zmod,Nat.card_fin] using h

theorem tail_span (X : Ω → G) (a : Ω × Ω) (w : Samples Ω t) :
    span X w ≤ span X (Fin.cons a w) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact AddSubgroup.subset_closure (show diff X w i ∈ Set.range (diff X (Fin.cons a w)) from
    ⟨i.succ,by simp [diff]⟩)

theorem head_span (X : Ω → G) (a : Ω × Ω) (w : Samples Ω t) :
    X a.1-X a.2 ∈ span X (Fin.cons a w) :=
  AddSubgroup.subset_closure (show X a.1-X a.2 ∈ Set.range (diff X (Fin.cons a w)) from
    ⟨0,by simp [diff]⟩)

variable [Finite G]

theorem width_mono (h : D ≤ E) : W.width D ≤ W.width E := by
  haveI : Nonempty (W.values D) := ⟨⟨_,0,rfl⟩⟩
  exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Set.ncard_le_ncard (W.values_mono h)))

theorem width_nonneg (D : AddSubgroup G) : 0 ≤ W.width D := by
  haveI : Nonempty (W.values D) := ⟨⟨_,0,rfl⟩⟩
  exact Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr Nat.card_pos)

theorem span_width [NeZero p] (hP : ∀ x : G, p • x = 0) (X : Ω → G) (w : Samples Ω t) :
    W.width (span X w) ≤ (t:ℝ) * Real.logb 2 p := by
  let D := span X w
  haveI : Nonempty (W.values D) := ⟨⟨_,0,rfl⟩⟩
  have h : Nat.card (W.values D) ≤ p^t :=
    (Nat.card_le_card_of_surjective (Set.rangeFactorization (fun x : D => W.view x.val))
      Set.rangeFactorization_surjective).trans (raw_size hP X w)
  rw [← Real.logb_pow,← Nat.cast_pow]
  exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr h)

variable {W}

omit [Finite G] in
theorem Packed.observed_size (B : W.Packed D r) : Nat.card (W.values D) = Nat.card B.Directions := by
  have e : W.values D = Set.range B.read := by
    ext a
    exact ⟨by rintro ⟨x,rfl⟩; exact ⟨_,B.read_project x⟩, by
      rintro ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := B.onto x
      exact ⟨y,rfl⟩⟩
  rw [e]
  exact Nat.card_congr (Equiv.ofInjective _ B.read_inj).symm

variable [Fact p.Prime]

theorem Packed.width_power (B : W.Packed D r) (hP : ∀ x : G, p • x = 0) :
    ∃ k : ℕ, Nat.card (W.values D) = p^k := by
  rw [B.observed_size]
  have h : IsPGroup p (Multiplicative B.Directions) := by
    intro a
    refine ⟨1,?_⟩
    change Multiplicative.ofAdd a.toAdd ^ p^1 = 1
    rw [pow_one,← ofAdd_nsmul,B.exponent hP]
    rfl
  exact (IsPGroup.iff_card (G := Multiplicative B.Directions)).mp h

theorem Packed.jump (B : W.Packed D r) (C : W.Packed E s) (hP : ∀ x : G, p • x = 0)
    (le : D ≤ E) {x : G} (hx : x ∈ E) (fresh : W.view x ∉ W.values D) :
    W.width D + Real.logb 2 p ≤ W.width E := by
  have lt : Nat.card (W.values D) < Nat.card (W.values E) :=
    Set.ncard_lt_ncard ⟨W.values_mono le,fun h => fresh (h ⟨⟨x,hx⟩,rfl⟩)⟩
  obtain ⟨a,ha⟩ := B.width_power hP
  obtain ⟨b,hb⟩ := C.width_power hP
  rw [ha,hb] at lt
  have hp : Nat.Prime p := Fact.out
  have hab : (a:ℝ)+1 ≤ b := by exact_mod_cast (Nat.pow_lt_pow_iff_right hp.one_lt).mp lt
  unfold width
  rw [ha,hb,Nat.cast_pow,Nat.cast_pow,Real.logb_pow,Real.logb_pow,
    ← add_one_mul]
  exact mul_le_mul_of_nonneg_right hab (Real.logb_nonneg (by norm_num)
    (by exact_mod_cast hp.one_lt.le))

end QIso.Entropy.Window

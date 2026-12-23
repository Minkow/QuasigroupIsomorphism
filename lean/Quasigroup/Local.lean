import Quasigroup.Counts
import Quasigroup.Paired
import Quasigroup.Subgroups

/-!
# Regenerating the sum of two local spaces (§6)

Only labels on the letters and differences *within one label* are
needed. Values of diff between distinct labels are arbitrary. In
particular the entire alphabet is never embedded into the group.
The regenerated subgroup is constructed in the actual sum group.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace QIso.Entropy
universe u v

structure LocalData (Ω : Type u) (G : Type v) [AddCommGroup G] where
  rel : Setoid Ω
  diff : Ω → Ω → G
  subtract : ∀ z x y, rel.r z x → rel.r z y → diff x z - diff y z = diff x y
  faithful : ∀ x y, rel.r x y → diff x y = 0 → x = y
  doubled : ∀ x y, rel.r x y → ∃ a b, rel.r a b ∧
    diff a b = diff x y + diff x y

namespace LocalData
variable {Ω : Type u} {G : Type v} [AddCommGroup G] (F : LocalData Ω G)

def atoms : Set G := {t | ∃ x y, F.rel.r x y ∧ F.diff x y = t}
def core := AddSubgroup.closure F.atoms

theorem mem {x y : Ω} (h : F.rel.r x y) : F.diff x y ∈ F.core :=
  AddSubgroup.subset_closure (show F.diff x y ∈ F.atoms from ⟨x, y, h, rfl⟩)

theorem same_labels (x y : Ω) :
    (F.rel.r x y ∧ F.diff x y ∈ F.core) ↔ F.rel.r x y :=
  ⟨And.left, fun h => ⟨h, F.mem h⟩⟩

theorem self_diff (x : Ω) : F.diff x x = 0 :=
  (F.subtract x x x (F.rel.iseqv.refl _) (F.rel.iseqv.refl _)).symm.trans (sub_self _)

def alphabet : Alphabet F.core where
  T := {x | x.val ∈ F.atoms}
  neg := by
    rintro t ⟨x, y, h, e⟩
    refine ⟨y, x, F.rel.iseqv.symm h, ?_⟩
    have h1 := F.subtract y y x (F.rel.iseqv.refl _) (F.rel.iseqv.symm h)
    rw [F.self_diff, zero_sub, e] at h1
    exact h1.symm
  double := by
    rintro t ⟨x, y, h, e⟩
    obtain ⟨a, b, hab, e'⟩ := F.doubled x y h
    rw [e] at e'
    exact ⟨a, b, hab, e'⟩
  gen := by
    let T := {x : F.core | x.val ∈ F.atoms}
    have over : F.core ≤ (AddSubgroup.closure T).map F.core.subtype := by
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      let y : F.core := ⟨x, AddSubgroup.subset_closure hx⟩
      exact AddSubgroup.mem_map.mpr ⟨y, AddSubgroup.subset_closure hx, rfl⟩
    apply top_unique
    intro x _
    obtain ⟨y, hy, he⟩ := AddSubgroup.mem_map.mp (over x.property)
    have e : y = x := Subtype.ext he
    exact e ▸ hy

variable [Fintype Ω]
def translate (z : Ω) (x : ↥(block F.rel z)) : F.core :=
  ⟨F.diff x.val z, F.mem (F.rel.iseqv.symm (mem_filter.mp x.property).2)⟩

theorem translate_inj (z : Ω) : Function.Injective (F.translate z) := by
  intro x y h
  have hx := (mem_filter.mp x.property).2
  have hy := (mem_filter.mp y.property).2
  have e : F.diff x.val z = F.diff y.val z := congrArg Subtype.val h
  exact Subtype.ext (F.faithful _ _ (F.rel.iseqv.trans (F.rel.iseqv.symm hx) hy)
    ((F.subtract z _ _ hx hy).symm.trans (sub_eq_zero.mpr e)))

def translated (z : Ω) : Finset F.core :=
  univ.image (F.translate z)

theorem translated_card (z : Ω) : (F.translated z).card = count F.rel z := by
  rw [translated, card_image_of_injective _ (F.translate_inj z), card_univ,
    Fintype.card_coe, count]

theorem differences (z : Ω) (x : F.core) (hx : x ∈ F.translated z)
    (y : F.core) (hy : y ∈ F.translated z) : x-y ∈ F.alphabet.T := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := mem_image.mp hy
  have ha := (mem_filter.mp a.property).2
  have hb := (mem_filter.mp b.property).2
  exact ⟨a.val, b.val, F.rel.iseqv.trans (F.rel.iseqv.symm ha) hb,
    (F.subtract z _ _ ha hb).symm⟩

variable [Finite G]
theorem cap (z : Ω) : count F.rel z ≤ Nat.card F.core := by
  letI := Fintype.ofFinite ↥F.core
  rw [← F.translated_card, Nat.card_eq_fintype_card]
  exact card_le_univ _

omit [Fintype Ω] in
theorem core_le : Nat.card F.core ≤ Nat.card G :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem core_score :
    score F.rel (Nat.card F.core) ≤ score F.rel (Nat.card G) ∧
      (score F.rel (Nat.card F.core) = score F.rel (Nat.card G) → F.core = ⊤) := by
  have pos : (0 : ℝ) < Nat.card F.core := Nat.cast_pos.mpr Nat.card_pos
  have le := F.core_le
  have log := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) pos
    (show (Nat.card F.core : ℝ) ≤ Nat.card G by exact_mod_cast le)
  unfold score
  refine ⟨by linarith, fun eq => ?_⟩
  apply AddSubgroup.eq_of_le_of_card_ge le_top
  have h : Nat.card G ≤ Nat.card F.core := by
    by_contra! lt
    have := Real.logb_lt_logb (by norm_num : (1 : ℝ)<2) pos
      (show (Nat.card F.core : ℝ) < Nat.card G by exact_mod_cast lt)
    linarith
  simpa using h

variable [Nonempty Ω]
/-- Every word produced by this theorem uses the true differences
from the occupied classes. Each such letter costs two original letters. -/
theorem shorten (x : F.core) :
    ∃ l : List ↥F.core, (∀ a ∈ l, a.val ∈ F.atoms) ∧ l.sum = x ∧
      2*(l.length : ℝ) ≤ 4*score F.rel (Nat.card G) + 2 := by
  letI := Fintype.ofFinite ↥F.core
  obtain ⟨z, _, big, _⟩ := large_block F.rel (Nat.card F.core) Nat.card_pos
  have ne : (F.translated z).Nonempty :=
    card_pos.mp (by rw [F.translated_card]; exact count_pos _ _)
  rw [← F.translated_card z, Nat.card_eq_fintype_card (α := ↥F.core)] at big
  have small := F.alphabet.short _ ne (F.differences z) _ big x
  obtain ⟨l, hl, hsum, hlen⟩ := F.alphabet.shortest x
  refine ⟨l, hl, hsum, ?_⟩
  rw [hlen]
  have h1 := (score_bounds F.rel F.cap).2.1
  rw [Nat.card_eq_fintype_card (α := ↥F.core)] at h1
  have h2 := F.core_score.1
  rw [Nat.card_eq_fintype_card (α := ↥F.core)] at h2
  linarith

/-- Constants in the application. The strict inequality uses a lower
bound on r, supplied there by the definition of r. -/
theorem feasible {r : ℝ} (hr : 6 ≤ r) (low : score F.rel (Nat.card G) ≤ 5*r/32)
    (x : F.core) :
    ∃ l : List ↥F.core, (∀ a ∈ l, a.val ∈ F.atoms) ∧ l.sum = x ∧
      2*(l.length : ℝ) < r := by
  obtain ⟨l, h, e, b⟩ := F.shorten x
  exact ⟨l, h, e, by linarith⟩

end LocalData
end QIso.Entropy

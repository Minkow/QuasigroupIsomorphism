import Quasigroup.Local

/-!
# Greatest minimizer in a family of short spaces (§6)

The code type E is only a set. Each pair of feasible spaces has an
actual finite abelian sum group, which can be different for every
pair. We do not postulate a group on E. The assumptions describe
representation of the short tables, one small comparison space, and
the rule for recognizing a subgroup whose elements have short words.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace QIso.Entropy
universe u v
variable {E : Type u} {Ω : Type v}

namespace Within
variable {J : Finset E}

def elements (S : Set ↥J) : Finset E :=
  J.filter fun x => ∃ h : x ∈ J, (⟨x,h⟩ : ↥J) ∈ S

theorem mem {S : Set ↥J} {x : E} :
    x ∈ elements S ↔ ∃ h : x ∈ J, (⟨x,h⟩ : ↥J) ∈ S := by
  rw [elements, mem_filter]
  exact ⟨And.right, fun h => ⟨h.choose, h⟩⟩

theorem sub (S : Set ↥J) : elements S ⊆ J :=
  fun _ h => (mem.mp h).choose

theorem card (S : Set ↥J) : (elements S).card = Nat.card S := by
  let e : ↥(elements S) ≃ ↥S := {
    toFun := fun x => ⟨⟨x.val, sub S x.property⟩, (mem.mp x.property).choose_spec⟩
    invFun := fun y => ⟨y.val.val, mem.mpr ⟨y.val.property, y.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem full [AddCommGroup ↥J] : elements ((⊤ : AddSubgroup ↥J) : Set ↥J) = J := by
  exact Subset.antisymm (sub _) (fun _ h => mem.mpr ⟨h, trivial⟩)

theorem inter [AddCommGroup ↥J] (A D : AddSubgroup ↥J) :
    elements ((A ⊓ D : AddSubgroup ↥J) : Set ↥J) =
    elements (A : Set ↥J) ∩ elements (D : Set ↥J) := by
  ext x
  rw [mem_inter, mem, mem, mem]
  constructor
  · rintro ⟨h, ha, hd⟩
    exact ⟨⟨h, ha⟩, ⟨h, hd⟩⟩
  · rintro ⟨⟨h, ha⟩, ⟨_, hd⟩⟩
    exact ⟨h, ha, hd⟩
end Within

/-- A sum chart has no optimization hypotheses. A difference uses two
letters. The word rule is required only for subgroups of this one sum. -/
structure SumChart (A D J : Finset E) [AddCommGroup ↥J]
    (R : Setoid Ω) (L : Finset E → Setoid Ω) (short : Finset (Finset E)) (r : ℝ) where
  first : AddSubgroup ↥J
  second : AddSubgroup ↥J
  first_codes : Within.elements (first : Set ↥J) = A
  second_codes : Within.elements (second : Set ↥J) = D
  spans : first ⊔ second = ⊤
  data : LocalData Ω ↥J
  same : data.rel = R
  labels : ∀ K : AddSubgroup ↥J, ∀ x y, (L (Within.elements (K : Set ↥J))).r x y ↔
    data.rel.r x y ∧ data.diff x y ∈ K
  word_rule : ∀ K : AddSubgroup ↥J,
    (∀ x : K, ∃ l : List ↥K, (∀ a ∈ l, a.val ∈ data.atoms) ∧ l.sum = x ∧
      2*(l.length : ℝ) < r) → Within.elements (K : Set ↥J) ∈ short

namespace SumChart
variable {A D J : Finset E} [AddCommGroup ↥J] {L : Finset E → Setoid Ω}
  {short : Finset (Finset E)} {r : ℝ} (C : SumChart A D J (L J) L short r)

include C
theorem order_bits :
    Real.logb 2 (A ∩ D).card + Real.logb 2 J.card =
    Real.logb 2 A.card + Real.logb 2 D.card := by
  have h := modular C.first C.second
  rw [C.spans] at h
  unfold bits at h
  simp only [← C.first_codes, ← C.second_codes]
  rw [← Within.inter, Within.card, Within.card, Within.card]
  rw [AddSubgroup.card_top, Nat.card_eq_fintype_card (α := ↥J), Fintype.card_coe] at h
  exact h

theorem relations (x y : Ω) :
    ((L (A ∩ D)).r x y ↔ (L A).r x y ∧ (L D).r x y) ∧
    ((L A).r x y → (L J).r x y) ∧ ((L D).r x y → (L J).r x y) := by
  simp only [← C.first_codes, ← C.second_codes]
  rw [← Within.inter, C.labels, C.labels, C.labels]
  simp only [← C.same, AddSubgroup.mem_inf]
  exact ⟨⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩, fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩,
    And.left, And.left⟩

variable [Fintype Ω] [Nonempty Ω]
theorem submod :
    score (L (A ∩ D)) (A ∩ D).card + score (L J) J.card ≤
    score (L A) A.card + score (L D) D.card := by
  have h := submodular uniform (L A) (L D) (L (A ∩ D)) (L J) uniform_positive
    (fun x y => (C.relations x y).1) (fun x y => (C.relations x y).2.1)
    (fun x y => (C.relations x y).2.2)
  unfold score
  linarith [C.order_bits]

theorem shorten (hr : 6 ≤ r) (low : score (L J) J.card ≤ 5*r/32) :
    ∃ W ∈ short, score (L W) W.card ≤ score (L J) J.card ∧
      (score (L W) W.card = score (L J) J.card → W = J) := by
  have cardJ : Nat.card ↥J = J.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← C.same, ← cardJ] at low
  let W := Within.elements (C.data.core : Set ↥J)
  have eq : L W = C.data.rel :=
    Setoid.ext fun x y => (C.labels C.data.core x y).trans (C.data.same_labels x y)
  refine ⟨W, C.word_rule _ (C.data.feasible hr low), ?_⟩
  simp only [eq, ← C.same, ← cardJ, show W.card = Nat.card C.data.core from Within.card _]
  refine ⟨C.data.core_score.1, fun h => ?_⟩
  unfold W
  rw [C.data.core_score.2 h, Within.full]
end SumChart

structure ShortFamily (Ω : Type v) [Fintype Ω] (E : Type u) (r : ℝ) where
  short : Finset (Finset E)
  L : Finset E → Setoid Ω
  sum : Finset E → Finset E → Finset E
  inter : ∀ A ∈ short, ∀ D ∈ short, A ∩ D ∈ short
  chart : ∀ A ∈ short, ∀ D ∈ short, ∃ _ : AddCommGroup ↥(sum A D),
    Nonempty (SumChart A D (sum A D) (L (sum A D)) L short r)
  reference : ∃ A ∈ short, score (L A) A.card ≤ 5*r/32
  large : 6 ≤ r

namespace ShortFamily
variable [Fintype Ω] [Nonempty Ω] {r : ℝ} (F : ShortFamily Ω E r)

def region : Region (Finset E) where
  feasible := F.short
  score W := score (F.L W) W.card
  size := Finset.card
  strict := fun _ _ h => card_lt_card h
  meet := (· ∩ ·)
  join := F.sum
  threshold := 5*r/32
  good := F.reference
  inter := F.inter
  left := by
    intro A ha D hd
    obtain ⟨inst, ⟨C⟩⟩ := F.chart A ha D hd
    exact le_trans (le_of_eq C.first_codes.symm) (Within.sub _)
  right := by
    intro A ha D hd
    obtain ⟨inst, ⟨C⟩⟩ := F.chart A ha D hd
    exact le_trans (le_of_eq C.second_codes.symm) (Within.sub _)
  submod := by
    intro A ha D hd
    obtain ⟨inst, ⟨C⟩⟩ := F.chart A ha D hd
    exact C.submod
  shorten := by
    intro A ha D hd low
    obtain ⟨inst, ⟨C⟩⟩ := F.chart A ha D hd
    exact C.shorten F.large low

theorem greatest : ∃! W, F.region.Greatest W := F.region.unique

end ShortFamily
end QIso.Entropy

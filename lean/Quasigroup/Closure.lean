import Quasigroup.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Generation, translations and refreshing a mark (§4)

Orbit indices are represented by an arbitrary transversal. No canonical
choice of representatives is required by the refresh rule.
-/
set_option autoImplicit false
open Function
namespace QIso.Table
universe u v
variable {α : Type u} {β : Type v} (P : Table α) (Q : Table β)

def gen (A : Set α) : Set α := {x | ∀ T : Set α, P.Closed T → A ⊆ T → x ∈ T}

theorem seed (A : Set α) : A ⊆ P.gen A :=
  fun _ hx _ _ h => h hx

theorem gen_closed (A : Set α) : P.Closed (P.gen A) :=
  fun _ _ hx hy T hT h => hT (hx T hT h) (hy T hT h)

theorem gen_le {A T : Set α} (hc : P.Closed T) (h : A ⊆ T) : P.gen A ⊆ T :=
  fun _ hx => hx T hc h

theorem gen_mono {A B : Set α} (h : A ⊆ B) : P.gen A ⊆ P.gen B :=
  P.gen_le (P.gen_closed B) (h.trans (P.seed B))

theorem gen_map {e : α ≃ β} (he : P.Iso Q e) (A : Set α) :
    e '' (P.gen A) = Q.gen (e '' A) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine hx (e ⁻¹' Q.gen (e '' A)) ?_ ?_
    · intro a b ha hb
      change e (P.mul a b) ∈ Q.gen (e '' A)
      rw [he]
      exact Q.gen_closed _ ha hb
    · exact fun a ha => Q.seed _ ⟨a, ha, rfl⟩
  · refine Q.gen_le ?_ (Set.image_mono (P.seed A))
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, P.gen_closed _ hx hy, he x y⟩

/-- The orbit relation contains forward translations and their inverses. -/
inductive Reach (P : Table α) (S : Set α) : α → α → Prop where
  | refl (x) : P.Reach S x x
  | left {a} (ha : a ∈ S) (x) : P.Reach S x (P.mul a x)
  | right {a} (ha : a ∈ S) (x) : P.Reach S x (P.mul x a)
  | symm {x y} (h : P.Reach S x y) : P.Reach S y x
  | trans {x y z} (h : P.Reach S x y) (k : P.Reach S y z) : P.Reach S x z

variable {S T X : Set α} {x y : α}
theorem reach_mono (hst : S ⊆ T) (h : P.Reach S x y) : P.Reach T x y := by
  induction h with
  | refl => exact .refl _
  | left ha x => exact .left (hst ha) x
  | right ha x => exact .right (hst ha) x
  | symm _ ih => exact ih.symm
  | trans _ _ ih jk => exact ih.trans jk

theorem reach_map {e : α ≃ β} (he : P.Iso Q e) (h : P.Reach S x y) :
    Q.Reach (e '' S) (e x) (e y) := by
  induction h with
  | refl => exact .refl _
  | left ha x => rw [he]; exact .left (Set.mem_image_of_mem e ha) _
  | right ha x => rw [he]; exact .right (Set.mem_image_of_mem e ha) _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jk => exact ih.trans jk

theorem orbit_size (A B : Finset α) (x : α)
    (h : ∀ y, P.Reach (A : Set α) x y → y ∈ B) : A.card ≤ B.card := by
  classical
  rw [← Finset.card_image_of_injective A (P.right x).injective]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  exact h _ (.left ha x)

variable [Finite α]
theorem reach_inside (hst : S ⊆ T) (hc : P.Closed T) (h : P.Reach S x y) :
    x ∈ T ↔ y ∈ T := by
  induction h with
  | refl => rfl
  | left ha x =>
    refine ⟨fun hx => hc (hst ha) hx, fun hy => ?_⟩
    simpa using (P.div_closed hc (Set.toFinite T) (hst ha) hy).1
  | right ha x =>
    refine ⟨fun hx => hc hx (hst ha), fun hy => ?_⟩
    simpa using (P.div_closed hc (Set.toFinite T) (hst ha) hy).2
  | symm _ ih => exact ih.symm
  | trans _ _ ih jk => exact ih.trans jk

def refresh (T X : Set α) : Set α := {y | y ∉ T ∧ ∃ x ∈ X, P.Reach T x y}

/-- The current subtable T must be *inside* the old closure. -/
theorem gen_refresh (hst : S ⊆ T) (ht : T ⊆ P.gen (S ∪ X)) :
    P.gen (T ∪ P.refresh T X) = P.gen (S ∪ X) := by
  apply Set.Subset.antisymm
  · refine P.gen_le (P.gen_closed _) (Set.union_subset ht ?_)
    rintro y ⟨_, x, hx, hr⟩
    exact (P.reach_inside ht (P.gen_closed _) hr).mp (P.seed _ (.inr hx))
  · refine P.gen_mono (Set.union_subset (hst.trans Set.subset_union_left) ?_)
    intro x hx
    by_cases h : x ∈ T
    · exact .inl h
    · exact .inr ⟨h, x, hx, .refl x⟩

omit [Finite α] in
/-- An old representative can serve at most one distinct new orbit. -/
theorem refresh_card (hst : S ⊆ T) (A B : Finset α)
    (covers : ∀ x ∈ X, ∃ a ∈ A, P.Reach S a x)
    (hit : ∀ b ∈ B, b ∈ P.refresh T X)
    (sep : ∀ b ∈ B, ∀ c ∈ B, P.Reach T b c → b = c) : B.card ≤ A.card := by
  have aux : ∀ b ∈ B, ∃ a ∈ A, P.Reach T a b := by
    intro b hb
    obtain ⟨_, x, hx, hr⟩ := hit b hb
    obtain ⟨a, ha, hs⟩ := covers x hx
    exact ⟨a, ha, (P.reach_mono hst hs).trans hr⟩
  choose f hf hr using aux
  let j : B → A := fun x => ⟨f x.val x.property, hf x.val x.property⟩
  refine Finset.card_le_card_of_injective (f := j) ?_
  rintro ⟨b, hb⟩ ⟨c, hc⟩ hbc
  have eq : f b hb = f c hc := congrArg Subtype.val hbc
  apply Subtype.ext
  have e := hr b hb
  rw [eq] at e
  exact sep b hb c hc (e.symm.trans (hr c hc))

end QIso.Table

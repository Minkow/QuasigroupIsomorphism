import Quasigroup.ForecastPointCost

/-! Stop generating an additive group immediately on crossing the cap. The scan requires no enumeration of the ambient group, even if the cap is much smaller than its order. -/
set_option autoImplicit false
namespace QIso.Forecast
open Finset Energy
universe u v w s t i j
variable {X : Type s} [AddCommGroup X] [DecidableEq X] {b r : ℕ} {S D : Finset X}

def grow (D : Finset X) :=
  (D ∪ D.image Neg.neg) ∪ (D ×ˢ D).image (fun p => p.1+p.2)

def keep (b : ℕ) (S : Finset X) : Option (Finset X) :=
  if S.card ≤ b then some S else none

def scan (b : ℕ) (S : Finset X) : ℕ → Option (Finset X)
  | 0 => keep b (insert 0 S)
  | r+1 => (scan b S r).bind fun D => keep b (grow D)

theorem growth (D : Finset X) : (grow D).card ≤ 2*D.card+D.card^2 := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  exact card_image_le.trans_eq (by rw [card_product,sq])

theorem retained (D : Finset X) : D ⊆ grow D :=
  fun _ x => mem_union_left _ (mem_union_left _ x)

def Within (S D : Finset X) :=
  0 ∈ D ∧ S ⊆ D ∧ (D : Set X) ⊆ AddSubgroup.closure (↑S : Set X)

def Reached (S D : Finset X) :=
  ∀ x : X, x ∈ D ↔ x ∈ AddSubgroup.closure (↑S : Set X)

theorem start_within (S : Finset X) : Within S (insert 0 S) := by
  refine ⟨mem_insert_self _ _,subset_insert _ _,?_⟩
  intro x h
  rcases mem_insert.mp h with rfl|u
  · exact AddSubgroup.zero_mem _
  exact AddSubgroup.subset_closure u

theorem grow_within (h : Within S D) : Within S (grow D) := by
  refine ⟨retained _ h.1,h.2.1.trans (retained _),?_⟩
  intro x m
  rcases mem_union.mp m with u|v
  · rcases mem_union.mp u with a|b
    · exact h.2.2 a
    obtain ⟨z,t,rfl⟩ := mem_image.mp b
    exact AddSubgroup.neg_mem _ (h.2.2 t)
  obtain ⟨⟨y,z⟩,w,rfl⟩ := mem_image.mp v
  obtain ⟨y',z'⟩ := mem_product.mp w
  exact AddSubgroup.add_mem _ (h.2.2 y') (h.2.2 z')

theorem fixed (h : Within S D) (e : grow D ⊆ D) : Reached S D := by
  let G : AddSubgroup X := {
    carrier := D
    zero_mem' := h.1
    add_mem' := fun {x y} a b => e (mem_union_right _
      (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨a,b⟩,rfl⟩))
    neg_mem' := fun {x} a => e (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨x,a,rfl⟩))) }
  have k : AddSubgroup.closure (S : Set X) ≤ G :=
    (AddSubgroup.closure_le _).mpr h.2.1
  exact fun _ => ⟨fun a => h.2.2 a,fun a => k a⟩

end QIso.Forecast


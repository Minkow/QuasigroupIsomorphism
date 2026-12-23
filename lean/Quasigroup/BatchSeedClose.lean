import Quasigroup.ProductScan
import Quasigroup.Compress

/-! Saturate a finite seed by scanning the multiplication table. The executable part refers only to multiplication and decidable equality. -/
set_option autoImplicit false
namespace QIso.BatchSeed
open Glue Grow Finset
universe u v w t
variable {α : Type u} [Fintype α] [DecidableEq α] (P : Table α)
  {k : ℕ}

def expand (X : Finset α) := X ∪ (X ×ˢ X).image (fun z => P.mul z.1 z.2)

def fill (X : Finset α) : ℕ → Finset α
  | 0 => X
  | i+1 => expand P (fill X i)

def close (X : Finset α) := fill P X (Fintype.card α)

omit [Fintype α] in
theorem enlarged (X : Finset α) : (↑(expand P X) : Set α) = more P ↑X := by
  ext z
  rw [Finset.mem_coe,expand,Finset.mem_union]
  constructor
  · rintro (h|h)
    · exact old _ _ h
    obtain ⟨⟨x,y⟩,m,rfl⟩ := Finset.mem_image.mp h
    have p := Finset.mem_product.mp m
    exact both P p.1 p.2
  rintro ⟨x,rfl⟩
  rcases x with x|⟨x,y⟩
  · exact Or.inl x.property
  exact Or.inr (Finset.mem_image.mpr ⟨(x.val,y.val),
    Finset.mem_product.mpr ⟨x.property,y.property⟩,rfl⟩)

omit [Fintype α] in
theorem layers (X : Finset α) (i : ℕ) : (↑(fill P X i) : Set α) = layer P ↑X i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [fill,enlarged,ih,layer]

theorem closed (X : Finset α) : close P X = P.generated X := by
  apply Finset.coe_injective
  rw [close,layers,stationary _ _ (Nat.card_eq_fintype_card.le)]
  exact Set.ext fun x => (P.in_generated _ x).symm
end QIso.BatchSeed


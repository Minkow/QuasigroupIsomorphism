import Quasigroup.ReturnMove

/-! A list of shifts denotes its binary subset sums. Their count and their transport require no field or choice of basis. -/
set_option autoImplicit false
namespace QIso.Summands
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) (S : Finset X) (L : List X) {W l d p s r k j : ℕ}

def twice (x : X) := S ∪ S.image fun y => y+x

def sums : List X → Finset X
  | [] => {0}
  | x::l => twice (sums l) x

def plus (C : Finset X) := (S ×ˢ C).image Energy.sums

omit [Fintype X]
theorem in_plus {C : Finset X} {x : X} :
    x ∈ plus S C ↔ ∃ y ∈ S, ∃ z ∈ C, y+z = x := by
  simp [plus,Energy.sums,mem_image,mem_product]
  aesop

theorem in_twice {x y : X} :
    y ∈ twice S x ↔ y ∈ S ∨ y-x ∈ S := by
  simp [twice,sub_eq_add_neg]

theorem twice_card (x : X) : (twice S x).card ≤ 2*S.card := by
  unfold twice
  exact (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add le_rfl card_image_le)

theorem count : (sums L).card ≤ 2^L.length := by
  induction L with
  | nil => simp [sums]
  | cons a xs ih =>
    rw [sums,List.length_cons,pow_succ']
    exact (twice_card _ a).trans (Nat.mul_le_mul_left 2 ih)

theorem empty : plus S (sums []) = S := by
  ext
  simp [in_plus,sums]

theorem cons (x : X) : plus S (sums (x::L)) = twice (plus S (sums L)) x := by
  ext z
  simp only [sums,in_twice,in_plus]
  constructor
  · rintro ⟨a,h,b,g,rfl⟩
    rcases g with u|u
    · exact Or.inl ⟨a,h,b,u,rfl⟩
    exact Or.inr ⟨a,h,b-x,u,by abel⟩
  rintro (⟨a,h,b,g,rfl⟩|⟨a,h,b,g,y⟩)
  · exact ⟨a,h,b,Or.inl g,rfl⟩
  exact ⟨a,h,b+x,Or.inr (by simpa),by rw [← add_assoc,y,sub_add_cancel]⟩

omit [Fintype Y] in
theorem sums_change (e : X ≃+ Y) :
    carries e.toEquiv (sums L) (sums (L.map e)) := by
  induction L with
  | nil => intro x; simp [sums]
  | cons a xs ih =>
    intro x
    simp only [List.map_cons,sums,in_twice]
    change e x ∈ _ ∨ e x - e a ∈ _ ↔ _
    rw [← map_sub]
    exact or_congr (ih _) (ih _)

end QIso.Summands


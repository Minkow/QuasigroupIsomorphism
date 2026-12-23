import Quasigroup.LocatedShort
import Quasigroup.PointExit

/-! Extract old names from the two point blocks and transfer the bounds to any containing stage. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
  {H : Stage P} {K : Stage Q} {M : Stage R}

namespace Stage
variable {A B : Finset H.Orbits} {c : ℕ}

structure Pair (H : Stage P) (c : ℕ) (A B : Finset H.Orbits) : Prop where
  left : A.card ≤ 2^c
  right : B.card ≤ 2^c
  growth : (c:ℝ) ≤ H.gain (A ∪ B)

theorem Pair.includeNames (h : H.Pair c A B) (J : Inclusion H K) :
    K.Pair c (A.image J.name) (B.image J.name) := by
  refine ⟨card_image_le.trans h.left,card_image_le.trans h.right,?_⟩
  rw [← image_union,J.gain]
  exact h.growth

theorem extract (H : Stage P) {E : Setoid α} {x y : α}
    (h : Glue.Escape P ↑H.S E (H.S.card*2^c) x y) :
    H.Pair c (H.touched (Glue.block E x)) (H.touched (Glue.block E y)) := by
  refine ⟨H.touched_size h.left,H.touched_size h.right,?_⟩
  have g := logCount_mono h.large.le
  rw [Set.union_assoc,← H.generated_by,Set.ncard_coe_finset,
    logCount_mul H.positive (by positivity),logCount_two,H.touched_union] at g
  unfold gain
  linarith

theorem Pair.list (h : H.Pair c A B) :
    H.Strict (H.short (A ∪ B)) ∧ (H.short (A ∪ B)).toFinset ⊆ A ∪ B ∧
    H.spanned (H.short (A ∪ B)).toFinset = H.spanned (A ∪ B) ∧
    Real.logb 2 (((2^c)^(H.short (A ∪ B)).length:ℕ):ℝ) ≤ H.gain (A ∪ B)*c ∧
    (c:ℝ) ≤ H.gain (A ∪ B) :=
  ⟨H.short_strict _,H.short_sub _,H.short_generates _,H.short_price _ _,h.growth⟩

end Stage

end QIso.Geometry


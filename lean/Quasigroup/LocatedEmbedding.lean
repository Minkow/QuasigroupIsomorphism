import Quasigroup.GrowthExit
import Quasigroup.Subtable

/-! An inclusion of located tables need not be onto the larger table. It must carry the whole known subtable onto the known subtable. -/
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

structure Inclusion (H : Stage P) (K : Stage Q) where
  i : α ↪ β
  prod : ∀ a b, i (P.mul a b) = Q.mul (i a) (i b)
  old : i '' (↑H.S : Set α) = ↑K.S

namespace Inclusion
variable (J : Inclusion H K)

omit [Fintype α] [Fintype β] in
theorem closed {A : Set α} (a : P.Closed A) : Q.Closed (J.i '' A) := by
  rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact ⟨_,a hx hy,J.prod x y⟩

omit [Fintype α] [Fintype β] in
theorem generate (A : Set α) : J.i '' P.gen A = Q.gen (J.i '' A) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,h,rfl⟩
    apply h (J.i ⁻¹' Q.gen (J.i '' A))
    · intro a b u v
      change J.i (P.mul a b) ∈ Q.gen (J.i '' A)
      rw [J.prod]
      exact Q.gen_closed _ u v
    exact fun _ h => Q.seed _ (Set.mem_image_of_mem J.i h)
  exact Q.gen_le (J.closed (P.gen_closed A)) (Set.image_mono (P.seed A))

omit [Fintype α] [Fintype β] in
theorem covers (y : β) (a : y ∈ K.S) : ∃ x ∈ H.S, J.i x = y :=
  show y ∈ J.i '' (↑H.S : Set α) from J.old.symm ▸ (show y ∈ (↑K.S : Set β) from a)

omit [Fintype α] [Fintype β] in
theorem from_old {x : α} (a : x ∈ H.S) : J.i x ∈ K.S :=
  show J.i x ∈ (↑K.S : Set β) from J.old ▸
    (show J.i x ∈ J.i '' (↑H.S : Set α) from ⟨x,a,rfl⟩)

omit [Fintype α] [Fintype β] in
include J in
theorem size : H.S.card = K.S.card := by
  rw [← Set.ncard_coe_finset,← Set.ncard_coe_finset,← J.old,
    Set.ncard_image_of_injOn J.i.injective.injOn]

omit [Fintype α] [Fintype β] in
theorem forward {x y : α} (u : H.relation x y) : K.relation (J.i x) (J.i y) := by
  change P.Reach _ _ _ at u
  induction u with
  | refl => exact Table.Reach.refl _
  | left h => rw [J.prod]; exact Table.Reach.left (J.from_old h) _
  | right h => rw [J.prod]; exact Table.Reach.right (J.from_old h) _
  | symm _ ih => exact Table.Reach.symm ih
  | trans _ _ ih t => exact Table.Reach.trans ih t

end Inclusion

end QIso.Geometry


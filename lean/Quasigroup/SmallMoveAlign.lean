import Quasigroup.SmallMoveDeck
import Quasigroup.SmallMoveDisplacement

/-! Each action with few possible displacement values appears in the readout. An inconsistent array may also yield an element, so any test on the output must use that element's actual displacement. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {S W : List G} {U : List X} {b n a s p : ℕ}

open Tensor Numbering
variable [DecidableEq X]

theorem align_eq [Finite X] {g : G} (u : Fin a → X) (size : Nat.card X ≤ b)
    (base : Sims.Base (⊤ : Subgroup G) (List.ofFn u)) (m : g ∈ groupOf S) :
    Sims.align (List.ofFn u) (Sims.table (List.ofFn u) b S)
      (target u (fun i => g • u i - u i)) = g := by
  have d : Sims.Base (⊤ : Subgroup G) (List.ofFn u ++ []) := by simpa
  have h := Sims.alignment size d S _ m (target_at u g)
  simp only [List.append_nil] at h
  apply (inv_mul_eq_one.mp)
  apply base _ (mem_top _)
  intro x hx
  rw [mul_smul,inv_smul_eq_iff]
  exact ((target_at u g x hx).trans (h.2 x hx).symm)

variable [Fact p.Prime] [Module (ZMod p) X] [Finite X]

omit [DecidableEq X] in
theorem array_hit (u : Fin a → X) (all : ∀ x, x ∈ U) {g : G}
    (h : Nat.card (moved (SmallSlot.action G X g)) ≤ p^s) :
    (fun i => g • u i - u i) ∈ arrays U p a s := by
  obtain ⟨v,c,d⟩ := basis_of_range _ h
  refine List.mem_flatMap.mpr ⟨v,all_words all _,List.mem_map.mpr ⟨fun i => c (u i),?_,?_⟩⟩
  · exact all_words (all_words List.mem_finRange) _
  · exact funext fun i => d (u i)

theorem deck_hit (u : Fin a → X) (all : ∀ x, x ∈ U)
    (base : Sims.Base (⊤ : Subgroup G) (List.ofFn u)) {g : G} (m : g ∈ groupOf S)
    (h : Nat.card (moved (SmallSlot.action G X g)) ≤ p^s) :
    g ∈ deck U p s u S :=
  List.mem_map.mpr ⟨_,array_hit u all h,align_eq u (Sims.size all) base m⟩

end QIso.SmallMove


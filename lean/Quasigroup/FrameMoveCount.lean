import Quasigroup.FrameMoveReturn
import Quasigroup.ShortAnswer
import Quasigroup.BaseOrder

/-! An additive generating list of at most the binary logarithm of the cell count separates all slot changes. It is needed only for the output bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot.Move
open Finset Short Glue Schreier Flatten ScalarOrbit
universe u v w
variable {s t r : Shape.{u}} {B C : Block.{u}} {Z : Type v}

open Multiplicative
variable {m : ℕ}

theorem short_base (s : Shape.{u}) (v : Fintype.card (Cell s) ≤ 2^m) :
    ∃ L : List (Cell s), Sims.Base (⊤ : Subgroup (Move s s)) L ∧ L.length ≤ m := by
  obtain ⟨L,_,b,c⟩ := Short.subset (Set.univ : Set (Multiplicative (Cell s)))
  rw [Subgroup.closure_univ] at b c
  refine ⟨L.map toAdd,?_,?_⟩
  · intro g _ h
    apply detect
    intro x
    rw [one_apply]
    let f : Multiplicative (Cell s) →* Multiplicative (Cell s) :=
      g.act.toAddMonoidHom.toMultiplicative
    have fixed : groupOf L ≤ f.eqLocus (MonoidHom.id _) := by
      apply (Subgroup.closure_le _).mpr
      intro y t
      exact congrArg ofAdd (h _ (List.mem_map.mpr ⟨y,t,rfl⟩))
    have a : ofAdd x ∈ groupOf L := b.symm ▸ Subgroup.mem_top _
    exact congrArg toAdd (show f (ofAdd x) = ofAdd x from fixed a)
  rw [List.length_map]
  have y := Nat.card_le_card_of_injective
    (fun u : (⊤ : Subgroup (Multiplicative (Cell s))) => u.val.toAdd)
    (fun _ _ h => Subtype.ext h)
  rw [Nat.card_eq_fintype_card (α := Cell s)] at y
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((c.trans y).trans v)

theorem small_group (s : Shape.{u}) (v : Fintype.card (Cell s) ≤ 2^m) :
    Nat.card (Move s s) ≤ 2^(m*m) := by
  obtain ⟨L,h,l⟩ := short_base s v
  refine h.size.trans ?_
  rw [Nat.card_eq_fintype_card,pow_mul]
  exact (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right
    (Nat.pow_pos (by decide : 0 < 2)) l)

end QIso.Plot.Move


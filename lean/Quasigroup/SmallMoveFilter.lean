import Quasigroup.SmallMoveAlign
import Quasigroup.SmallMovePool

/-! Use the displacement of the realized group element, so a spurious alignment can only produce a repeat. The resulting pool is exactly invariant under conjugation. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {S W : List G} {U : List X} {b n a s p : ℕ}

open Tensor Numbering
variable [DecidableEq X]

def changes (U : List X) (g : G) := (U.map (fun x => g • x - x)).toFinset.card

theorem changes_eq (all : ∀ x, x ∈ U) (g : G) :
    changes U g = Nat.card (moved (SmallSlot.action G X g)) := by
  have eq : (↑(U.map (fun x => g • x - x)).toFinset : Set X) =
      moved (SmallSlot.action G X g) := by
    ext x
    simp only [Finset.mem_coe,List.mem_toFinset,List.mem_map,all,true_and,moved,Set.mem_range]
    rfl
  rw [changes,←Set.ncard_coe_finset,eq]
  rfl

variable [DecidableEq G]

def pool (U : List X) (p s : ℕ) (u : Fin a → X) (S : List G) :=
  ((deck U p s u S).filter (fun g => decide (changes U g ≤ p^s))).dedup

theorem pool_length (size : U.length = p^a) (s : ℕ) (u : Fin a → X) (S : List G) :
    (pool U p s u S).length ≤ p^(2*a*s) :=
  (List.dedup_sublist _).length_le.trans ((List.length_filter_le ..).trans_eq
    (deck_length size s u S))

variable [Fact p.Prime] [Module (ZMod p) X] [Finite X]
    (u : Fin a → X) (all : ∀ x, x ∈ U)
    (base : Sims.Base (⊤ : Subgroup G) (List.ofFn u)) (gen : groupOf S = ⊤)
include all base gen

theorem member_pool (s : ℕ) (g : G) :
    g ∈ pool U p s u S ↔ Nat.card (moved (SmallSlot.action G X g)) ≤ p^s := by
  rw [pool,List.mem_dedup,List.mem_filter,decide_eq_true_iff,changes_eq all]
  exact ⟨And.right,fun h => ⟨deck_hit u all base (gen.ge (mem_top _)) h,h⟩⟩

theorem stable_pool (s : ℕ) :
    stable (pool U p s u S) := by
  intro x m g
  rw [member_pool u all base gen,map_mul,map_mul,map_inv]
  exact (unshift _ _).trans ((member_pool u all base gen s x).mp m)

end QIso.SmallMove


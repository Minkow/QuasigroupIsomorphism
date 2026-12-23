import Quasigroup.FibreActionWidth
import Quasigroup.BatchSeedSingle

/-! Each batch gets a detecting k-tuple by padding its greedy roots with an old point. Empty root sets and k = 0 are covered. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Family.Call V a b O}
def tuples (k : ℕ) (p : H →* Perm α) : Board H where
  X := Fin k → α
  labels := alphabet _
  act := {
    toFun g := Equiv.arrowCongr (Equiv.refl _) (p g)
    map_one' := by
      rw [map_one]
      rfl
    map_mul' g h := by
      rw [map_mul]
      rfl
  }

theorem tuple_degree (k : ℕ) (p : H →* Perm α) :
    (tuples k p).degree = Fintype.card α ^ k := by
  change Nat.card (Fin k → α) = _
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card]

theorem pad (h : BatchSeed.Cap V k) (i : V.Names) :
    ∃ t : Fin k → α, (∀ x ∈ BatchSeed.roots V i, ∃ j, t j = x) ∧
      (∀ j, t j ∈ V.H.S ∨ V.label (t j) = i) := by
  let R := BatchSeed.roots V i
  have cap : Fintype.card ↥R ≤ Fintype.card (Fin k) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact (BatchSeed.few V h i).1
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le cap
  obtain ⟨x,hx⟩ := V.H.present
  let t := Function.extend φ (fun z => z.val) (fun _ => x)
  have e (z : R) : t (φ z) = z.val := φ.injective.extend_apply ..
  refine ⟨t,fun y hy => ⟨_,e ⟨y,hy⟩⟩,fun j => ?_⟩
  by_cases a : ∃ z, φ z = j
  · obtain ⟨z,rfl⟩ := a
    rw [e]
    exact Or.inr (BatchSeed.present V i z.property)
  rw [show t j = x from Function.extend_apply' _ _ _ a]
  exact Or.inl hx
end QIso.FibreAction


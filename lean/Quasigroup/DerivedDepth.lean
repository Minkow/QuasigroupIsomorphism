import Quasigroup.DerivedHalt
import Quasigroup.BaseOrder

/-! The initial cap may be much larger than the number of discarded
layers. Exact stopping recovers that number without a class bound as input. -/
set_option autoImplicit false
namespace QIso.NormalList
open Subgroup Schreier Short
universe u
variable {G : Type u} [Group G] {S T U : List G} {member : G → List G → Bool}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

open Separation

theorem still_bot (n : ℕ) : derived (⊥ : Subgroup G) n = ⊥ :=
  (show Perfect (⊥ : Subgroup G) from bot_unique (commutator_le_self _)).stays n

theorem remains (H : Subgroup G) (i j : ℕ) :
    derived H (i+j) = derived (derived H i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc,derived,ih]
    rfl

theorem Stopped.minimal {H : Subgroup G} {r : ℕ × List G} {n t : ℕ}
    (h : Stopped H n r) (ends : derived H t = ⊥) : r.1 ≤ t := by
  by_contra! k
  apply h.first t k
  rw [ends]
  exact bot_unique (commutator_le_self _)

theorem Stopped.exact_depth {H : Subgroup G} {r : ℕ × List G} {n t : ℕ} [Finite G]
    (h : Stopped H n r) (room : Nat.card G < 2^(n+1))
    (ends : derived H t = ⊥) :
    derived H r.1 = ⊥ ∧ r.1 ≤ t := by
  refine ⟨?_,h.minimal ends⟩
  rw [←h.exact,h.final]
  have stab := stable H ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans_lt room)
  rw [←stab.stays t,←remains,add_comm,remains,ends,still_bot]

def depth (member : G → List G → Bool) (S : List G) (b : ℕ) (T : List G) :=
  (halt member S b b (select member T)).1

include ok in
theorem depth_correct [Finite G] {b t : ℕ} (room : Nat.card G < 2^(b+1))
    (gen : groupOf S = ⊤) {H : Subgroup G} [H.Normal] (source : groupOf T = H)
    (ends : derived H t = ⊥) :
    derived H (depth member S b T) = ⊥ ∧
      ∀ i, derived H i = ⊥ → depth member S b T ≤ i := by
  have e := (generates ok T).trans source
  haveI : (groupOf (select member T)).Normal := by rw [e]; infer_instance
  have h := halts ok room gen b (select member T)
  rw [e] at h
  exact ⟨(h.exact_depth room ends).1,fun _ k => h.minimal k⟩

end QIso.NormalList

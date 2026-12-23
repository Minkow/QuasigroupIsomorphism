import Quasigroup.SmallMoveCenter
import Quasigroup.NormalSaturation

/-! Start a normal closure with one candidate. Every generator produced by the bounded saturation procedure remains in the same conjugation-invariant list. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {S T W : List G} {b r k : ℕ}
    {member : G → List G → Bool} (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

def candidates (member : G → List G → Bool) (S W : List G) (k : ℕ) :=
  W.map fun x => NormalList.compute member S [x] k

theorem extend_pool (closed : stable W) (i : ∀ x ∈ T, x ∈ W)
    (S : List G) (k : ℕ) :
    ∀ x ∈ NormalList.extend member S k T, x ∈ W := by
  induction k generalizing T with
  | zero => exact i
  | succ k ih =>
    rw [NormalList.extend]
    cases e : NormalList.missing member S T with
    | none => exact i
    | some g =>
      apply ih
      intro x m
      rcases List.mem_cons.mp m with rfl|t
      · have u : x ∈ NormalList.sweep S T := List.mem_of_find?_eq_some e
        obtain ⟨a,_,v⟩ := List.mem_flatMap.mp u
        obtain ⟨y,h,rfl⟩ := List.mem_map.mp v
        exact closed y (i y h) a
      exact i x t

theorem in_pool (closed : stable W) (m : T ∈ candidates member S W k) :
    ∀ x ∈ T, x ∈ W := by
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
  apply extend_pool closed
  intro x t
  exact (List.mem_singleton.mp ((Short.contained member [a]).subset t)).symm ▸ h

variable [Finite G] (gen : groupOf S = ⊤) (room : Nat.card G < 2^(k+1))
include gen ok room

theorem computed (x : G) :
    groupOf (NormalList.compute member S [x] k) = normalClosure {x} ∧
    2^(NormalList.compute member S [x] k).length ≤ Nat.card G := by
  simpa using NormalList.exact ok gen k room [x]

theorem candidates_normal (m : T ∈ candidates member S W k) : (groupOf T).Normal := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
  rw [(computed ok gen room x).1]
  infer_instance

theorem candidates_short (m : T ∈ candidates member S W k) : T.length ≤ k := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((computed ok gen room x).2.trans_lt room))

end QIso.SmallMove


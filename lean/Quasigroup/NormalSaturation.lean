import Quasigroup.NormalList

/-! Each insertion doubles the subgroup. At the fuel cutoff no
further insertion is possible. -/
set_option autoImplicit false
namespace QIso.NormalList
open Subgroup Schreier Short
universe u
variable {G : Type u} [Group G] {S T U : List G} {member : G → List G → Bool}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

variable [Finite G]

theorem in_G (T : List G) : Nat.card (groupOf T) ≤ Nat.card G :=
  Nat.card_le_card_of_injective _ Subtype.val_injective

include ok

theorem add_one {g : G} (h : missing member S T = some g)
    (small : 2^T.length ≤ Nat.card (groupOf T)) :
    2^(g::T).length ≤ Nat.card (groupOf (g::T)) := by
  have lt : groupOf T < groupOf (g::T) :=
    lt_of_le_not_ge (by rw [Short.extend]; exact le_sup_right)
      (fun le => new_element ok h (le (subset_closure List.mem_cons_self)))
  rw [List.length_cons,pow_succ']
  exact (Nat.mul_le_mul_left 2 small).trans (Short.doubles lt)

theorem fill (gen : groupOf S = ⊤) (b : ℕ)
    (room : Nat.card G < 2^(b+T.length+1)) (small : 2^T.length ≤ Nat.card (groupOf T)) :
    let L := extend member S b T
    (groupOf L).Normal ∧ groupOf T ≤ groupOf L ∧
      groupOf L ≤ normalClosure {x | x ∈ T} ∧ 2^L.length ≤ Nat.card (groupOf L) := by
  induction b generalizing T with
  | zero =>
    have e : missing member S T = none := by
      cases k : missing member S T with
      | none => rfl
      | some g =>
        have h := (add_one ok k small).trans (in_G _)
        rw [List.length_cons] at h
        rw [zero_add] at room
        exact False.elim ((Nat.not_le.mpr room) h)
    exact ⟨finished ok gen e,le_rfl,(Subgroup.closure_le _).mpr subset_normalClosure,small⟩
  | succ b ih =>
    simp only [extend]
    match e : missing member S T with
    | none => exact ⟨finished ok gen e,le_rfl,(Subgroup.closure_le _).mpr subset_normalClosure,small⟩
    | some g =>
      have r : Nat.card G < 2^(b+(g::T).length+1) := by
        rw [List.length_cons,show b + (T.length+1) = b+1+T.length by omega]
        exact room
      obtain ⟨n,l,u,s⟩ := ih r (add_one ok e small)
      refine ⟨n,le_trans ?_ l,u.trans (normalClosure_le_normal ?_),s⟩
      · rw [Short.extend]; exact le_sup_right
      intro x m
      rcases List.mem_cons.mp m with rfl|h
      · exact preserved ((Subgroup.closure_le _).mpr subset_normalClosure)
          (List.mem_of_find?_eq_some e)
      exact subset_normalClosure h

theorem exact (gen : groupOf S = ⊤) (b : ℕ) (room : Nat.card G < 2^(b+1))
    (U : List G) :
    let L := compute member S U b
    groupOf L = normalClosure {x | x ∈ U} ∧ 2^L.length ≤ Nat.card G := by
  have r := room.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show b+1 ≤ b+(select member U).length+1 by omega))
  obtain ⟨n,l,u,s⟩ := fill ok gen b r (short ok U)
  rw [generates ok] at l
  let L := compute member S U b
  haveI : (groupOf L).Normal := n
  refine ⟨le_antisymm (u.trans (normalClosure_le_normal ?_)) (normalClosure_le_normal ?_),
    s.trans (in_G _)⟩
  · intro x m
    exact subset_normalClosure ((contained member U).subset m)
  exact (Subgroup.closure_le _).mp l

end QIso.NormalList

import Quasigroup.LatinOrder

/-! The subgroup record has at most 3 + b(b+2) entries when the table has at most 2^b symbols. This applies to the combined output even with role changes. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α]
  {n : ℕ}
variable {σ τ : Roles} {p q : Labels α}
  {g h : Perm (Point α)} (d : Miller.Order α)
variable (P Q : Table α) (a : α × α)
namespace Mode
variable (m : Mode) (C : Provider α)

include d a in
theorem log_card {b : ℕ} (s : Fintype.card α ≤ 2^b) :
    Nat.card (m.aut P) ≤ 2^(3+b*(b+2)) := by
  obtain ⟨j,k,h⟩ := m.bound d P a
  have pos : 0 < Fintype.card α := (pow_pos (by decide : 0 < 2) _).trans_le k
  have le : j ≤ b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (k.trans s)
  apply h.trans
  rw [pow_add,pow_mul,← pow_add,add_comm 2]
  exact Nat.mul_le_mul (by decide)
    ((Nat.pow_le_pow_right pos (Nat.add_le_add_right le _)).trans (Nat.pow_le_pow_left s _))

theorem limit {r : Perm (Point α)} {L : List (Perm (Point α))}
    (ok : m.answer d P Q a C = some (r,L)) :
    L.length ≤ 3+((Fintype.card α).log2+1)*((Fintype.card α).log2+3) := by
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((m.emits d P Q a C ok).2.2.2.trans (m.log_card d P a Nat.lt_log2_self.le))

end Mode

end QIso.Latin


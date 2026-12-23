import Quasigroup.TargetTable

/-! The number of representatives is bounded by the target base length times the target degree. The number of generated candidates also uses the source order in logarithmic scale. -/
set_option autoImplicit false
namespace QIso.Sims.Target
open Short
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X] [Fintype X]
  {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

def volume (member : G → List G → Bool) : List X → List G → ℕ
  | [], _ => 0
  | x::U, S =>
    let V := Position.generators S x
    V.length + volume member U (select member V)

def entries (A : Rows G X) := (A.rows.map (fun t => t.2.length)).sum

theorem stored (member : G → List G → Bool) (U : List X) (S : List G) :
    entries (build member U S) ≤ U.length*Fintype.card X := by
  induction U generalizing S with
  | nil => simp [entries,build]
  | cons x U ih =>
    rw [build,entries,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm _ (Fintype.card X)]
    exact Nat.add_le_add (Position.tour_bound S x) (ih _)

variable [Finite G]
include ok

theorem last (U : List X) (S : List G) (small : 2^S.length ≤ Nat.card (groupOf S)) :
    2^(build member U S).kernel.length ≤ Nat.card (groupOf (build member U S).kernel) := by
  induction U generalizing S with
  | nil => exact small
  | cons x U ih => exact ih _ (Short.short ok _)

theorem volume_le (U : List X) (S : List G) (small : 2^S.length ≤ Nat.card (groupOf S)) :
    volume member U S ≤ U.length*(2*Nat.log2 (Nat.card G)*Fintype.card X) := by
  induction U generalizing S with
  | nil => simp [volume]
  | cons x U ih =>
    have z : S.length ≤ Nat.log2 (Nat.card G) :=
      Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        ((small.trans (groupOf S).card_le_card_group).trans_lt Nat.lt_log2_self))
    rw [volume,List.length_cons,Nat.succ_mul,add_comm _ (2*Nat.log2 _*_)]
    exact Nat.add_le_add ((Position.gen_bound S x).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ z))) (ih _ (Short.short ok _))

end QIso.Sims.Target

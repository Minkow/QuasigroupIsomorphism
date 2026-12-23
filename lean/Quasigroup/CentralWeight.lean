import Quasigroup.CommutatorJoins

/-! Number the lower central series by the number of letters.
Level zero is the ambient group. This convention also permits
letters from other normal subgroups in a mixed commutator. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

def level (H : Subgroup G) : ℕ → Subgroup G
  | 0 => ⊤
  | 1 => H
  | k+2 => ⁅level H (k+1),H⁆

instance level_normal (H : Subgroup G) [H.Normal] (n : ℕ) : (level H n).Normal := by
  induction n with
  | zero => rw [level]; infer_instance
  | succ n ih =>
    cases n with
    | zero => rw [level]; infer_instance
    | succ n =>
      rw [level]
      exact @Subgroup.commutator_normal _ _ _ _ ih _

theorem decrease (H : Subgroup G) [H.Normal] : Antitone (level H) := by
  apply antitone_nat_of_succ_le
  intro i
  cases i with
  | zero => exact le_top
  | succ i => exact commutator_le_left (level H (i+1)) H

theorem extra (H : Subgroup G) [H.Normal] (j : ℕ) :
    ⁅level H j,H⁆ ≤ level H (j+1) := by
  cases j with
  | zero => exact commutator_le_right _ H
  | succ j => exact le_rfl

theorem weight (H : Subgroup G) [H.Normal] (i j : ℕ) :
    ⁅level H i,level H j⁆ ≤ level H (i+j) := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    match i with
    | 0 =>
      rw [zero_add]
      exact commutator_le_right _ _
    | 1 =>
      rw [commutator_comm,Nat.one_add]
      exact extra H j
    | i+2 =>
      change ⁅⁅level H (i+1),H⁆,level H j⁆ ≤ level H (i+2+j)
      apply rotate
      · rw [commutator_comm H (level H j),commutator_comm _ (level H (i+1)),
          show i+2+j = i+1+(j+1) by omega]
        exact (commutator_mono le_rfl (extra H j)).trans (ih _ (by omega) _)
      rw [commutator_comm (level H j),show i+2+j = i+1+j+1 by omega]
      exact (commutator_mono (ih (i+1) (by omega) j) le_rfl).trans (extra _ _)

def derived (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | i+1 => ⁅derived H i,derived H i⁆

instance derived_normal (H : Subgroup G) [H.Normal] (i : ℕ) : (derived H i).Normal := by
  induction i with
  | zero => exact inferInstanceAs H.Normal
  | succ i ih => exact @Subgroup.commutator_normal _ _ _ _ ih ih

theorem doubles (H : Subgroup G) [H.Normal] (i : ℕ) :
    derived H i ≤ level H (2^i) := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [derived,pow_succ,Nat.mul_two]
    exact (commutator_mono ih ih).trans (weight _ _ _)

def ClassLE (H : Subgroup G) (n : ℕ) := level H (n+1) = ⊥

theorem ClassLE.kills [H.Normal] {m n : ℕ} (c : ClassLE H m) (large : m < n) :
    level H n = ⊥ := bot_unique ((decrease H large).trans_eq c)

theorem ClassLE.ends [H.Normal] {m t : ℕ} (c : ClassLE H m) (large : m < 2^t) :
    derived H t = ⊥ := bot_unique ((doubles H t).trans_eq (c.kills large))

end QIso.Separation

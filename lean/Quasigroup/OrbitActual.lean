import Quasigroup.OrbitTraffic

/-! The number of passes is controlled by the number of cosets reached, even if the given stopping bound is much larger. Multiple successful passes cannot occur at the same list length. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short
universe u
variable {G : Type u} [Group G] {test : G → Bool} {S T : List G} {b n m : ℕ}

theorem actual_passes (h : (grow test S n T).length ≤ b) :
    queries test S n T ≤ (b+1-T.length)*(2*S.length*b*b) := by
  induction n generalizing T with
  | zero => rw [queries]; exact Nat.zero_le _
  | succ n ih =>
    have len : T.length ≤ b := (grow_length ..).trans h
    rw [queries, show b+1-T.length = b-T.length+1 by omega, Nat.succ_mul,add_comm (_*_)]
    apply Nat.add_le_add (batch_le len)
    rw [grow] at h
    cases e : next test S T with
    | none => exact Nat.zero_le _
    | some x =>
      rw [e] at h
      simpa only [List.length_cons,Nat.add_sub_add_right] using ih h

theorem actual_queries (h : (tour test S n).length ≤ b) :
    trialCost test S n ≤ (b+1)*(2*S.length*b*b) := by
  rw [trialCost,Nat.succ_mul]
  apply Nat.add_le_add _ (batch_le h)
  have p := actual_passes (T := [(1:G)]) (test := test) (S := S) (n := n) h
  simpa using p

theorem actual_reads {price : G → ℕ} (w : ∀ x, price x ≤ m)
    (h : (tour test S n).length ≤ b) :
    fullReads test price S n ≤ (b+1)*(2*S.length*b*b)*m :=
  (fullReads_le w _ _ _).trans (Nat.mul_le_mul_right _ (actual_queries h))

end QIso.Schreier


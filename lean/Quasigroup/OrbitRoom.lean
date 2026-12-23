import Quasigroup.OrbitList

/-! A coset scan that stopped within its budget is unchanged under any larger budget. Neither the exact index nor the subgroup order is required by the algorithm. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short
universe u v w
variable {G : Type u} [Group G] {test : G → Bool} {S T : List G} {b n m : ℕ}

theorem extend_grow (h : (grow test S n T).length < T.length+n) (le : n ≤ m) :
    grow test S m T = grow test S n T := by
  induction n generalizing T m with
  | zero => simp [grow] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [grow] at h
      rw [grow,grow]
      cases e : next test S T with
      | none => rfl
      | some x =>
        rw [e] at h
        apply ih _ (Nat.le_of_succ_le_succ le)
        simpa only [List.length_cons,Nat.add_right_comm _ 1,Nat.add_assoc] using h

theorem extend_tour (h : (tour test S n).length ≤ n) (le : n ≤ m) :
    tour test S m = tour test S n := by
  refine extend_grow ?_ le
  change (tour test S n).length < 1+n
  omega

theorem grow_length (test : G → Bool) (S T : List G) (n : ℕ) :
    T.length ≤ (grow test S n T).length := by
  induction n generalizing T with
  | zero => rw [grow]
  | succ n ih =>
    rw [grow]
    cases next test S T with
    | none => exact le_rfl
    | some x => exact (Nat.le_succ T.length).trans (ih (x::T))

end QIso.Schreier


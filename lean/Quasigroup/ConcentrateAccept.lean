import Quasigroup.ConcentrateSieve

/-! A test on the size of the returned set suffices even on a target with no matching transporter. Reject the empty set explicitly. -/
set_option autoImplicit false
open scoped Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {S : Finset X} {T : Finset Y} {e : X ≃+ Y}
  (c : Energy.carries e.toEquiv S T) (U : AddSubgroup X)
variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {p W g d k a : ℕ} {η ζ : ℝ}
open Forecast
variable (A : Finset X)
variable {x : X}

def accept (k : ℕ) (x : X) :=
  decide (0 < A.card ∧ 3*A.card ≤ (slice A k x).card*(4*2^(k+1)))

theorem accepted : accept A k x = true ↔ A.Nonempty ∧
    3*radius k*Energy.num A/4 ≤ Energy.num (slice A k x) := by
  rw [accept,decide_eq_true_eq,card_pos,div_le_iff₀ (by norm_num),
    show 3*radius k*Energy.num A = 3*Energy.num A/2^(k+1) by
      rw [radius_eq,div_eq_mul_inv,mul_right_comm],
    div_le_iff₀ (by positivity),mul_assoc (Energy.num _)]
  unfold Energy.num
  norm_cast

theorem available (h : A.Nonempty) (b : dyadic k*Energy.num A^3 ≤ Energy.power A) :
    ∃ x ∈ A, accept A k x = true := by
  obtain ⟨a,y,z⟩ := Energy.good A (radius k) h (rpos _) (by
    rw [radius,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact b)
  exact ⟨a,y,(accepted _).mpr ⟨h,by rwa [slice_eq]⟩⟩

include c in
theorem accept_move (x : X) : accept T k (e x) = accept S k x := by
  have i : T.card = S.card := Nat.cast_injective (R := ℝ) c.size
  have j : (slice T k (e x)).card = (slice S k x).card :=
    Nat.cast_injective (R := ℝ) (slice_move (k := k) c x).size
  rw [accept,accept,i,j]

theorem covers (u : accept A k x = true) :
    (slice A k x).card ≤ A.card ∧ A.card ≤ 2^(k+2)*(slice A k x).card := by
  refine ⟨card_le_card (by rw [slice_eq]; exact Energy.sub A _ _),?_⟩
  have a := (of_decide_eq_true (show decide (_ ∧ _) = true from u)).2
  rw [← mul_assoc,mul_comm _ 4,mul_assoc] at a
  rw [pow_succ _ (k+1),mul_right_comm,mul_comm (2^(k+1))]
  omega

theorem positive (u : accept A k x = true) : (slice A k x).Nonempty := by
  obtain ⟨v,w⟩ := (accepted _).mp u
  exact Energy.num_pos.mp (lt_of_lt_of_le (by
    have := rpos k
    have := Energy.num_pos.mpr v
    positivity) w)

end QIso.Concentration


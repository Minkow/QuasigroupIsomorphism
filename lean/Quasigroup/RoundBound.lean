import Quasigroup.UpdatePieces

/-! A single numerical estimate for every simultaneous round. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Updates
open Finset
universe v
variable {X : Type v} [DecidableEq X] [Fintype X] {A : Finset X} {C s : ℕ}
    {F : Rows X} {U : Updates X}

def tested (U : Updates X) (A : Finset X) (C s : ℕ) (F : Rows X) :=
  gapFibres A C s F ∧
  ∀ S : Finset X, S.card ≤ s →
    (U.extras F S).card ≤ (C*s)^(5*s) ∧
    (∀ I ∈ U.extras F S, I.card ≤ C^(s+1)) ∧
    Gap A.card C S.card (U.next A C s F S).card

omit [Fintype X] in
theorem union_seven (a b c d e f g : Finset X) :
    (a ∪ b ∪ c ∪ d ∪ e ∪ f ∪ g).card ≤
      a.card + b.card + c.card + d.card + e.card + f.card + g.card := by
  iterate 6
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
  exact le_rfl

theorem total {W H : ℕ} (w : 7 ≤ W) (h : H = W^(s+1)) (sl : 3 ≤ s) :
    H + H*(H*H) + H*H + H*H + H^3 + H*(H+H) + H^5*H ≤ W^(10*s) := by
  have wh : W ≤ H := h ▸ Nat.le_pow (by omega)
  have pos : H > 0 := by omega
  have pp (i : ℕ) (hi : i ≤ 6) : H^i ≤ H^6 := Nat.pow_le_pow_right pos hi
  have a := pp 1 (by decide)
  have b := pp 2 (by decide)
  have c := pp 3 (by decide)
  have d : 2*H^2 ≤ H^3 := by
    rw [pow_succ' H 2]
    exact Nat.mul_le_mul_right _ (by omega)
  have e : 7*H^6 ≤ W^(10*s) := by
    calc
      _ ≤ H * H^6 := Nat.mul_le_mul_right _ (by omega)
      _ = W^((s+1)*7) := by rw [pow_mul,← h,pow_succ' H 6]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_one] at a
  apply le_trans _ e
  rw [show H^5*H = H^6 by ring,← pow_two,show H*(H+H) = 2*H^2 by ring,
    show H*H^2 = H^3 by ring]
  omega

theorem round_bound (hc : 10 ≤ C) (hs : 3 ≤ s) (hm : (C*s)^(100*s) ≤ A.card)
    (thirds : ∀ x y, (U.thirds x y).card ≤ 3*C) (h : tiny C s F)
    (test : U.tested A C s F) {S : Finset X} (size : S.card ≤ s) :
    (U.next A C s F S).card ≤ (C*s)^(10*s) := by
  let W := C*s
  let H := W^(s+1)
  have wh : 3*C ≤ W := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hs
  have c : C ≤ W := by omega
  have sh : s ≤ W := Nat.le_mul_of_pos_left _ (by omega)
  have e : W ≤ H := Nat.le_pow (by omega)
  have h₀ : C > 0 := by omega
  have m : 0 < A.card := (pow_pos (show 0 < W by omega) _).trans_le hm
  have f : C^(s+1) ≤ H := Nat.pow_le_pow_left c _
  have g := (h.le h₀ size).trans f
  have sH : S.card ≤ H := by omega
  obtain ⟨aux,rows,_⟩ := test.2 S size
  rw [next,if_pos size]
  refine (union_seven _ _ _ _ _ _ _).trans (le_trans ?_
    (total (H := H) (W := W) (by omega) rfl hs))
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add g ((forward_cost thirds _).trans
      (Nat.mul_le_mul g (Nat.mul_le_mul g (wh.trans e))))) ?_) ?_) ?_) ?_) ?_
  · exact (card_biUnion_le_card_mul S _ (C^(s+1)) (fun y _ =>
      h.le h₀ ((card_le_card (erase_subset _ _)).trans size))).trans (Nat.mul_le_mul sH f)
  · exact (squeeze_cost h₀ h _).trans (Nat.mul_le_mul g f)
  · apply (wide_cost h₀ m h _).trans
    unfold H
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left c _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (backward_cost h₀ test.1 S).trans (Nat.mul_le_mul sH (Nat.add_le_add f f))
  · refine (card_biUnion_le_card_mul _ id _ rows).trans (Nat.mul_le_mul (aux.trans ?_) f)
    unfold H
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)

end QIso.Geometry.Updates

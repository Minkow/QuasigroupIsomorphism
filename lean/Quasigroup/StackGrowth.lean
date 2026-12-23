import Quasigroup.StackRefresh

/-! All four kinds of growth are paid from a single reserve. In particular no separate global bound on the number of joint extensions is needed. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Stack
universe u v w

variable {s : Scale} {x y u v z f g b : ℝ} {L M : List Frame} {r q : Frame} {k : ℕ}

inductive Fee (s : Scale) (g f : ℝ) : Prop
  | small (gain : 1 ≤ g) (charge : f ≤ s.d/s.z)
  | rapid (t : ℝ) (pos : 0 ≤ t) (gain : s.z*(t+1) ≤ g) (charge : f ≤ t*s.d)
  | pair (gain : s.z^6 ≤ g) (charge : f ≤ s.a*s.d*s.z^3 + 2*s.d + g*s.z^6)
  | joint (gain : s.d/(2*s.z) ≤ g) (charge : f ≤ s.a*s.d*s.z^3)

theorem Fee.bound (e : Fee s g f) : 1 ≤ g ∧ f*s.z ≤ (2*s.a+3)*g*s.d := by
  have p := s.zpos
  have d := s.dpos
  have c := s.constant
  have b (t : 1 ≤ g) (w : f*s.z ≤ g*s.d) : 1 ≤ g ∧ f*s.z ≤ (2*s.a+3)*g*s.d := by
    have j := mul_le_mul_of_nonneg_right (show 1 ≤ 2*s.a+3 by linarith)
      (mul_nonneg (zero_le_one.trans t) d.le)
    exact ⟨t,by linarith⟩
  cases e with
  | small v h =>
    exact b v (by linarith [(le_div_iff₀ p).mp h,mul_le_mul_of_nonneg_right v d.le])
  | rapid t a v h =>
    have w := Budget.rapid_growth d.le p le_rfl a v
    exact b (by linarith [s.positive,mul_nonneg a p.le]) ((le_div_iff₀ p).mp (h.trans w))
  | pair v h =>
    have z := Budget.two_batches s.positive s.power c v
    have i := (one_le_pow₀ s.positive).trans v
    have w := mul_nonneg c (mul_nonneg (zero_le_one.trans i) d.le)
    exact ⟨i,by linarith [(le_div_iff₀ p).mp (h.trans z)]⟩
  | joint v h =>
    have m := (div_le_iff₀ (by linarith : 0 < 2*s.z)).mp v
    have i : 1 ≤ g := by
      apply le_of_mul_le_mul_right _ (show 0 < 2*s.z by linarith)
      linarith [s.wide]
    have w : s.z^4 ≤ 2*g := by
      apply le_of_mul_le_mul_right _ p
      rw [← pow_succ]
      change s.z^5 ≤ _
      linarith [(pow_le_pow_right₀ s.positive (by decide : 5 ≤ 7)).trans s.power]
    exact ⟨i,by
      linarith [mul_le_mul_of_nonneg_right h p.le,
        mul_le_mul_of_nonneg_left w (mul_nonneg c d.le),
        mul_nonneg (zero_le_one.trans i) d.le]⟩

theorem grow (p : Valid s x L) (t : Refresh L M) (e : Fee s (y-x) f) :
    potential s y M + f + 1 ≤ potential s x L := by
  apply paid
  obtain ⟨j,b⟩ := e.bound
  have w := t.pays p (show x ≤ y by linarith)
  linarith [mul_le_mul_of_nonneg_right j s.dpos.le,s.wide,s.zpos]

end QIso.Stack


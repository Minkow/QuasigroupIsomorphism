import Quasigroup.StackRefresh

/-! Pushing, replacing and popping all pay for their branch fee and one extra bit, including unary operations. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Stack
universe u v w

variable {s : Scale} {x y u v z f g b : ℝ} {L M : List Frame} {r q : Frame} {k : ℕ}

theorem push (h : Valid s x (r::L)) (e : r.start = x) (j : (f+1)*(8*s.z) ≤ top s L*r.radius) :
    potential s x (r::L) + f + 1 ≤ potential s x L := by
  apply paid
  have p := mul_le_mul_of_nonneg_left h.head.within h.tail.parent
  unfold reserve
  rw [debt,e]
  linarith

theorem root (h : Valid s x [r]) (e : r.start = x) :
    potential s x [r] + 0 + 1 ≤ potential s x [] := by
  apply push h e
  rw [top]
  linarith [s.wide,s.zpos,mul_le_mul_of_nonneg_left h.head.positive s.dpos.le]

theorem push_fee (p : 1 ≤ v) (z : 0 ≤ s.z) (n : (u+1)*(8*s.z) ≤ b) (j : f ≤ u*v) :
    (f+1)*(8*s.z) ≤ v*b := by
  linarith [mul_le_mul_of_nonneg_left n (zero_le_one.trans p),
    mul_le_mul_of_nonneg_right j z,mul_le_mul_of_nonneg_right p z]

theorem launch (h : Valid s x (r::L)) (e : r.start = x)
    (n : (u+1)*(8*s.z) ≤ r.radius) (j : f ≤ u*top s L) :
    potential s x (r::L) + f + 1 ≤ potential s x L :=
  push h e (push_fee h.tail.top_bounds.1 s.zpos.le n j)

theorem replace (p : Valid s x (r::L)) (e : q.start = r.start) (d : q.radius = r.radius)
    (l : 0 ≤ u) (n : q.mark ≤ r.mark - (u+1)*(8*s.z)) (j : f ≤ u*r.radius) :
    potential s x (q::L) + f + 1 ≤ potential s x (r::L) := by
  apply paid
  have t := push_fee p.head.positive s.zpos.le
    (by linarith : (u+1)*(8*s.z) ≤ r.mark-q.mark) j
  have m := mul_le_mul_of_nonneg_left p.head.size (show 0 ≤ r.mark-q.mark by
    linarith [mul_nonneg l s.zpos.le,s.zpos])
  unfold reserve
  rw [debt,debt,e,d]
  linarith

theorem pop (p : Valid s x (r::L)) (e : r.radius ≤ 2*(x-r.start)) :
    potential s x L + 0 + 1 ≤ potential s x (r::L) := by
  apply paid
  have t : 16*s.z ≤ top s L*r.radius := by
    by_cases n : L = []
    · have a := p.head.positive
      rw [n,top]
      linarith [s.wide,mul_le_mul_of_nonneg_left a s.dpos.le]
    have a := p.head.launched n
    have b : 2 ≤ top s L := by linarith [p.head.size,s.positive]
    linarith [mul_le_mul_of_nonneg_left a p.tail.parent,
      mul_le_mul_of_nonneg_right b s.zpos.le]
  have b := mul_le_mul_of_nonneg_left e p.tail.parent
  have u := mul_nonneg p.tail.parent p.head.nonneg
  unfold reserve
  rw [debt]
  linarith

end QIso.Stack


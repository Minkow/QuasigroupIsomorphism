import Quasigroup.StackGrowth
import Quasigroup.StackChanges

/-! The local transition rules refer only to a parent, an intended child, and a local price. A rejecting branch may still use its intended source state. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Stack
universe u v w

variable {s : Scale} {x y u v z f g b : ℝ} {L M : List Frame} {r q : Frame} {k : ℕ}

inductive Move (s : Scale) : ℝ → List Frame → ℝ → List Frame → ℝ → Prop
  | start {x f : ℝ} {r : Frame} (stamp : r.start = x) (bound : r.radius ≤ s.d)
      (size : 1 ≤ r.radius) (good : 0 ≤ r.mark) (small : r.mark ≤ r.radius)
      (free : f ≤ 0) : Move s x [] x [r] f
  | down {x f : ℝ} {r q : Frame} {L} (t : ℝ) (pos : 0 ≤ t) (stamp : q.start = x)
      (shrink : 4*q.radius ≤ 3*r.radius) (good : 0 ≤ q.mark)
      (room : (t+1)*(8*s.z) ≤ q.mark) (small : q.mark ≤ q.radius)
      (price : f ≤ t*r.radius) : Move s x (r::L) x (q::r::L) f
  | change {x f : ℝ} {r q : Frame} {L} (t : ℝ) (pos : 0 ≤ t) (stamp : q.start = r.start)
      (fixed : q.radius = r.radius) (good : 0 ≤ q.mark)
      (smaller : q.mark ≤ r.mark-(t+1)*(8*s.z))
      (price : f ≤ t*r.radius) : Move s x (r::L) x (q::L) f
  | up {x f : ℝ} {r : Frame} {L} (half : r.radius ≤ 2*(x-r.start))
      (free : f ≤ 0) : Move s x (r::L) x L f
  | increase {x f L y M} (bound : y ≤ s.d) (marks : Refresh L M)
      (fee : Fee s (y-x) f) : Move s x L y M f

theorem Move.progress (m : Move s x L y M f) (p : Valid s x L) (b : x ≤ s.d) :
    Valid s y M ∧ x ≤ y ∧ y ≤ s.d ∧ potential s y M + f + 1 ≤ potential s x L := by
  cases m with
  | @start x r t e n v w a =>
    have q : Valid s x [r] := .cons p ⟨t.le,n,e,v,w,by simp,by simp⟩
    exact ⟨q,le_rfl,b,by linarith [root q t]⟩
  | @down x r q L t pos stamp shrink good room small price =>
    have le := room.trans small
    have n : 8*s.z ≤ q.radius := by linarith [mul_nonneg pos s.zpos.le]
    have a : Valid s x (q::r::L) := .cons p ⟨stamp.le,by linarith [s.positive],
      show q.radius ≤ r.radius by linarith [s.zpos],good,small,fun _ => shrink,fun _ => n⟩
    exact ⟨a,le_rfl,b,launch a stamp le price⟩
  | @change x r q L t pos stamp fixed good smaller price =>
    have R : Refresh (r::L) (q::L) := .cons (Refresh.refl p.tail) stamp fixed good
      (by linarith [mul_nonneg pos s.zpos.le,s.zpos])
    exact ⟨R.valid p le_rfl,le_rfl,b,replace p stamp fixed pos smaller price⟩
  | up h e => exact ⟨p.tail,le_rfl,b,by linarith [pop p h]⟩
  | increase e t w =>
    have g : x ≤ _ := sub_nonneg.mp (zero_le_one.trans w.bound.1)
    exact ⟨t.valid p g,g,e,grow p t w⟩

end QIso.Stack


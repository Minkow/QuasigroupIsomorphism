import Quasigroup.StackBounds

/-! Only the marks can change during a refresh, and they can only decrease. Growth changes the debt at a controlled rate even with every ancestor pending. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Stack
universe u v w

variable {s : Scale} {x y u v z f g b : ℝ} {L M : List Frame} {r q : Frame} {k : ℕ}

inductive Refresh : List Frame → List Frame → Prop
  | nil : Refresh [] []
  | cons {L M : List Frame} {r q : Frame} (below : Refresh L M)
      (same : q.start = r.start) (frozen : q.radius = r.radius)
      (pos : 0 ≤ q.mark) (drop : q.mark ≤ r.mark) : Refresh (r::L) (q::M)

namespace Refresh

theorem parent (s : Scale) (t : Refresh L M) : top s M = top s L := by
  cases t with
  | nil => rfl
  | cons _ _ w _ _ => exact w

theorem empty (t : Refresh L M) : L = [] ↔ M = [] := by cases t <;> simp

theorem refl (p : Valid s x L) : Refresh L L := by
  induction p with
  | nil => exact .nil
  | cons _ w ih => exact .cons ih rfl rfl w.nonneg le_rfl

theorem valid (t : Refresh L M) (p : Valid s x L) (g : x ≤ y) : Valid s y M := by
  induction t with
  | nil => exact .nil
  | cons w e n u v ih =>
    have h := p.head
    have b := w.parent s
    apply Valid.cons (ih p.tail)
    exact ⟨e.le.trans (h.started.trans g),h.positive.trans_eq n.symm,
      n.le.trans (h.size.trans_eq b.symm),u,v.trans (h.within.trans_eq n.symm),
      fun l => by rw [n,b]; exact h.shrink (mt w.empty.mp l),
      fun l => (h.launched (mt w.empty.mp l)).trans_eq n.symm⟩

theorem drop (t : Refresh L M) (p : Valid s x L) :
    debt s x L ≤ debt s y M + 5*exposure s L*(y-x) := by
  induction t with
  | nil => simp [debt,exposure]
  | @cons L M r q w e n u v ih =>
    rw [debt,debt,exposure,e,n,w.parent s]
    linarith [ih p.tail,mul_le_mul_of_nonneg_left v p.tail.parent]

theorem pays (t : Refresh L M) (p : Valid s x L) (g : x ≤ y) :
    (16*s.a+32) * (y-x) * s.d ≤ reserve s x L - reserve s y M := by
  have a := mul_le_mul_of_nonneg_right p.exposure_le (sub_nonneg.mpr g)
  unfold reserve Scale.rate
  linarith [t.drop (y := y) p]

end Refresh

theorem paid (e : (f+1)*(8*s.z) ≤ reserve s x L - reserve s y M) :
    potential s y M + f + 1 ≤ potential s x L := by
  unfold potential
  have p : 0 < 8*s.z := by linarith [s.zpos]
  have b := (le_div_iff₀ p).mpr e
  rw [sub_div] at b
  linarith

end QIso.Stack


import Quasigroup.StackMove

/-! A branch may omit impossible images or keep an explicitly rejecting child. Only an upper bound on the number of children is needed. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Stack
universe u v w

variable {s : Scale} {x y u v z f g b : ℝ} {L M : List Frame} {r q : Frame} {k : ℕ}

theorem Fee.mono (h : Fee s g f) (v : b ≤ f) : Fee s g b := by
  cases h with
  | small a d => exact .small a (v.trans d)
  | rapid t p a d => exact .rapid t p a (v.trans d)
  | pair a d => exact .pair a (v.trans d)
  | joint a d => exact .joint a (v.trans d)

theorem Move.mono (h : Move s x L y M f) (v : b ≤ f) :
    Move s x L y M b := by
  cases h with
  | start t e n u w a => exact .start t e n u w (v.trans a)
  | down t e n u w a p c => exact .down t e n u w a p (v.trans c)
  | change t e n u w a c => exact .change t e n u w a (v.trans c)
  | up a c => exact .up a (v.trans c)
  | increase e t w => exact .increase e t (w.mono v)

end QIso.Stack


import Quasigroup.Calls

/-! A potential on the current call stack. Frames are stored from the innermost call outwards. The parent radius of a root is d. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Stack
universe u v w

structure Scale where
  d : ℝ
  z : ℝ
  a : ℝ
  positive : 1 ≤ z
  wide : 16*z ≤ d
  power : z^7 ≤ d
  constant : 0 ≤ a

namespace Scale

theorem zpos (s : Scale) : 0 < s.z := lt_of_lt_of_le zero_lt_one s.positive
theorem big (s : Scale) : 1 ≤ s.d := by linarith [s.wide,s.positive]
theorem dpos (s : Scale) : 0 < s.d := lt_of_lt_of_le zero_lt_one s.big

def rate (s : Scale) := 16*s.a+57

theorem rate_pos (s : Scale) : 0 ≤ s.rate := by unfold rate; linarith [s.constant]

end Scale

structure Frame where
  start : ℝ
  radius : ℝ
  mark : ℝ

def top (s : Scale) : List Frame → ℝ
  | [] => s.d
  | r::_ => r.radius

structure Fits (s : Scale) (x : ℝ) (L : List Frame) (r : Frame) : Prop where
  started : r.start ≤ x
  positive : 1 ≤ r.radius
  size : r.radius ≤ top s L
  nonneg : 0 ≤ r.mark
  within : r.mark ≤ r.radius
  shrink : L ≠ [] → 4*r.radius ≤ 3*top s L
  launched : L ≠ [] → 8*s.z ≤ r.radius

inductive Valid (s : Scale) (x : ℝ) : List Frame → Prop
  | nil : Valid s x []
  | cons {L r} (ok : Valid s x L) (fit : Fits s x L r) : Valid s x (r::L)

def exposure (s : Scale) : List Frame → ℝ
  | [] => 0
  | _::L => exposure s L + top s L

def debt (s : Scale) (x : ℝ) : List Frame → ℝ
  | [] => 0
  | r::L => debt s x L + top s L * (2*r.radius - r.mark - 5*(x-r.start))

def reserve (s : Scale) (x : ℝ) (L : List Frame) :=
  10*s.d^2 + s.rate*s.d*(s.d-x) - debt s x L

def potential (s : Scale) (x : ℝ) (L : List Frame) := reserve s x L / (8*s.z)

structure State (s : Scale) where
  x : ℝ
  stack : List Frame
  range : 0 ≤ x ∧ x ≤ s.d
  valid : Valid s x stack

def State.budget {s : Scale} (A : State s) := potential s A.x A.stack

end QIso.Stack


import Quasigroup.SignedTest

/-! Pointwise fixation of the six hyperbolic pairs and invariance of
the pairing imply the required row equations and commutations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable (P : Fin 6 ↪ I) {L N : Set (Side × I)}

structure Steady (P : Fin 6 ↪ I) (s : Shape K) (g : A I K) : Prop where
  iso : ∀ v w, s.form (g v) (g w) = s.form v w
  fix : ∀ d r x, g (atom d (P r) x) = atom d (P r) x

namespace Steady
variable {P} {g : A I K} (h : Steady P s g)
include h

theorem invariant (a z : V I K) : signal s (g a) (g z) = signal s a z :=
  congrArg Neg.neg (h.iso z a)

theorem fixed (d : Side) (r : Fin 6) (z : V I K) : row d (P r) (g z) = row d (P r) z := by
  have t := h.invariant (atom (opp d) (P r) (weight s (opp d) 1)) z
  rwa [h.fix,read_as_signal,read_as_signal] at t

theorem step_comm (d : Side) (i j : Fin 6) (x : K) : Commute (step s d (P i) (P j) x) g := by
  apply AddMonoidHom.ext
  intro v
  change step s d (P i) (P j) x (g v) = g (step s d (P i) (P j) x v)
  rw [step_apply,step_apply,map_add,map_add,h.fix,h.fix,h.fixed,h.fixed]

theorem fixed_twin (d : Side) (r : Fin 6) (z : V I K) :
    twin s d (P r) (g z) = twin s d (P r) z :=
  congrArg (sign s d * ·) (h.fixed (opp d) r z)

theorem covariant (d e : Side) {a a' : band K L} {b b' : band K N}
    (ha : a'.val = g a.val) (hb : b'.val = g b.val) :
    (readings P s d e L N).Covariant g a a' b b' (middle P s e) (last P s e) := by
  constructor
  · apply AddMonoidHom.ext
    intro z
    exact congrArg (atom e (P 5)) (h.fixed e 3 z)
  · apply AddMonoidHom.ext
    intro z
    exact congrArg (atom d (P 2))
      (show signal s a'.val (g z) = signal s a.val z by rw [ha,h.invariant])
  · apply AddMonoidHom.ext
    intro z
    exact congrArg (atom e (P 5))
      (show signal s b'.val (g z) = signal s b.val z by rw [hb,h.invariant])
  · apply AddMonoidHom.ext
    intro z
    change atom d (P 2) (signal s a'.val b'.val * twin s e (P 3) (g z)) =
      atom d (P 2) (signal s a.val b.val * twin s e (P 3) z)
    rw [ha,hb,h.invariant,h.fixed_twin]
  · exact (h.step_comm _ _ _ _).mul_left (h.step_comm _ _ _ _)
  exact h.step_comm _ _ _ _

end Steady

end QIso.Signed

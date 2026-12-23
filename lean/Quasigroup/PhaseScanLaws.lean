import Quasigroup.PhaseScanMove

/-! An erased certificate for the executable action. It requires only the group generators and a position deck at run time. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

variable {A : Type w} [AddCommGroup A] [AddAction A X]
    {d : Shifts.Normalizer G A X} (r : d.Represents (groupOf S))
variable [DecidableEq X] [Fintype X]
open FlagScan
variable {B : Deck X}
include r

structure Law (n : ℕ) [NeZero n] (B : Deck X) (S : List G) : Prop where
  valid : ∀ (a : Index n B S) (g : G), (transport B S g a.val).1 ∈ keys n B S
  one : ∀ a : Index n B S, (transport B S 1 a.val).1 = a.val
  product : ∀ (g h : G) (a : Index n B S), (transport B S (g*h) a.val).1 =
    (transport B S g (transport B S h a.val).1).1
  change : ∀ (g h : G) (a : Index n B S), (transport B S (g*h) a.val).2 =
    (transport B S h a.val).2 + (transport B S g (transport B S h a.val).1).2

theorem key_product (g h : G) (a : Index n B S) : (transport B S (g*h) a.val).1 =
    (transport B S g (transport B S h a.val).1).1 := by
  have m := moved r (B := B) (models r a) (g*h)
  have u := moved r (B := B) (moved r (B := B) (models r a) h) g
  rw [d.send_mul] at m
  let j : Index n B S := ⟨_,valid_move r a h⟩
  exact congrArg Subtype.val ((unique_key r B _).unique
    (y₁ := ⟨_,valid_move r a (g*h)⟩) (y₂ := ⟨_,valid_move r j g⟩) m u)

theorem law : Law n B S := by
  refine ⟨valid_move r,?_,key_product r,?_⟩
  · intro a
    have m := moved r (B := B) (models r a) 1
    rw [d.send_one] at m
    exact congrArg Subtype.val ((unique_key r B (model r n B a)).unique
      (y₁ := ⟨_,valid_move r a 1⟩) m (models r a))
  · intro g h a
    have m := moved r (B := B) (models r a) h
    rw [adjusted r (models r a),adjusted r (models r a),adjusted r m,d.send_mul,d.compose]
    rw [key_product r]
    abel

end QIso.PhaseScan


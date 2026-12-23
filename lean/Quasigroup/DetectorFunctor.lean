import Quasigroup.DetectorElementary

/-! Naturality of the elementary quotient on represented points. No functoriality is asserted for the section selecting representatives. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps Moving
universe u v w t i j
variable {G : Type u} [Group G] {H P : Subgroup G} {s : G}
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {A : Type i} [AddCommGroup A] [DistribMulAction H A]
    {R : Section H V X} {D E : AddSubgroup V}
    {p : ℕ} [Fact p.Prime]
attribute [local instance high] both mapsSMul
set_option maxHeartbeats 790000

variable {I : Type j} {J : Type t} {N : I → Space.{u,i} p H} {n : ℕ}

namespace Elementary
variable {Q : Type j} [Group Q]

def push (p : ℕ) (f : Q →* Q) (a : Quot p Q) : Quot p Q :=
  point p (f (pick a))

theorem push_point (p : ℕ) (f : Q →* Q) (u : Q) :
    push p f (point p u) = point p (f u) := by
  apply Subtype.ext
  funext c
  apply read (fun x => c.val (f x)) _ (right (point p u))
  intro x y; dsimp only; rw [map_mul]; exact c.property _ _

theorem push_add (p : ℕ) (f : Q →* Q) (a b : Quot p Q) :
    push p f (a+b) = push p f a + push p f b := by
  obtain ⟨x,rfl⟩ := onto p Q a
  obtain ⟨y,rfl⟩ := onto p Q b
  rw [←add,push_point,push_point,push_point,map_mul,add]

theorem push_zero (p : ℕ) (f : Q →* Q) : push p f 0 = 0 := by
  have e := push_add p f 0 0
  rw [zero_add] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

end Elementary

end QIso.Detector


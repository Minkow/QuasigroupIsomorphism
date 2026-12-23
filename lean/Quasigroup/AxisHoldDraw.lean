import Quasigroup.AxisHoldCost
import Quasigroup.AxisScreenMeasure

/-! A single sampling space works for all subgroups of bounded index. Each successful draw places the entire prescribed frame, including its retraction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisHold
open Matrix Glue.Frame Module AxisFrame SmallIndex
universe u v w t s
variable {K : Type v} [Field K] {I : Type w} [Fintype I] [DecidableEq I]
    {N : Type t} [Fintype N] [DecidableEq N] {J : Type s} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 14600
set_option synthInstance.maxHeartbeats 190000


open AxisScreen
variable [Finite K] {d r b : ℕ}
    (h : Ample (Fintype.card N) (Nat.card K) d r b)
    (f : Split K I N)

abbrev Sample (K : Type v) [Field K] (I : Type w) (N : Type t) :=
  Pair K (I → K) (N → K)

instance sampleFinite : Finite (Sample K I N) := finite_space K _

def spin (h : Ample (Fintype.card N) (Nat.card K) d r b) (few : Fintype.card I ≤ 5)
    (y : Sample K I N) : SpecialLinearGroup N K :=
  draw f (by have := h.space; have := h.copies; omega) y

def Hit (e : I ↪ J) (P : Subgroup (SpecialLinearGroup N K)) (g : SpecialLinearGroup N K) :=
  ∃ F : SpecialLinearGroup J K →* SpecialLinearGroup N K, F.range ≤ P ∧
    ∀ x : SpecialLinearGroup I K, F ((coord K e).push x) = g * f.push x * g⁻¹

theorem many (few : Fintype.card I ≤ 5) (e : I ↪ J) (le : Fintype.card J ≤ 6*r)
    (P : Subgroup (SpecialLinearGroup N K)) (idx : P.index ≤ 2^d) :
    draws (Sample K I N) (fun y => Hit f e P (spin f h few y)) (3600*b) := by
  obtain ⟨B,dim,room,cost⟩ := budget h P idx few
  have ch : draws (Sample K I N) (Good (A B) (C B)) (3600*b) :=
    (chance B room).trans (Nat.mul_le_mul_right _ cost)
  apply ch.mono
  intro y good
  have := h.copies
  obtain ⟨F,inP,move⟩ := align B f y e (le.trans dim) (by omega)
    (by have := h.space; omega) good
  exact ⟨F,by rintro _ ⟨x,rfl⟩; exact inP x,move⟩

end QIso.AxisHold


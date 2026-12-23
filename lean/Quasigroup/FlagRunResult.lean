import Quasigroup.FlagRunUniform

/-! The flag search returns the full solution coset on the original spaces. Its quantitative guarantees describe recursive calls and generator lists, without assigning a unit running time to any call. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Carry Wiring Shifts FlagFrame FlagShear Short Schreier Glue
universe u v w z
variable {I : Type v} {A : I → Axis.{u}} {X : Type (max u v)} {Z : Type z}
    [MulAction (Changes A) X] [Fintype X] {d n m T a : ℕ} {η τ : ℝ}

structure Result (A : I → Axis.{u}) (d : ℕ) (R H : Changes A → Prop)
    (tree : Search (Changes A × List (Changes A))) (out : State (Changes A)) : Prop where
  nodes : (tree.nodes:ℝ) ≤ 2^(23*(d:ℝ)^((2:ℝ)-σ))
  before : ∀ u L, Stack.combine tree = some (u,L) → L.length+1 ≤ tree.nodes*(d^2+1)
  exact : (reply out).Correct R
  empty : tree.empty = true ↔ ¬∃ g, R g
  reject : out = none ↔ ¬∃ g, R g
  short : ∀ u L, out = some (u,L) → R u ∧ L.length ≤ d^2 ∧ ∀ g, g ∈ groupOf L ↔ H g

theorem rejects {R : Changes A → Prop} {out : State (Changes A)}
    (h : (reply out).Correct R) : out = none ↔ ¬∃ g, R g := by
  cases out with
  | none => exact iff_of_true rfl (Reply.rejected.mp h)
  | some t =>
    have e : R t.1 := Reply.contains h
    exact iff_of_false (by simp) (fun a => a ⟨_,e⟩)

theorem Result.replace {R H R' H' : Changes A → Prop}
    {tree : Search (Changes A × List (Changes A))} {out : State (Changes A)}
    (h : Result A d R H tree out) (v : ∀ g, R g ↔ R' g) (w : ∀ g, H g ↔ H' g) :
    Result A d R' H' tree out :=
  (show R = R' from funext fun g => propext (v g)) ▸
    (show H = H' from funext fun g => propext (w g)) ▸ h

variable [Fintype I] {c e : X → Z}

theorem specification (h : Room d (size d))
    (r : (configure d n (size d)).Ready A (Nat.card X))
    (P : Plan A c e (configure d n (size d))) (D : P.Data) :
    Result A d (ScalarOrbit.Matches c e) (ScalarOrbit.Matches c c)
      (P.tree D (start A)) (P.answer D (start A)) := by
  have k := (Records.matches_iff _ _).mp (P.result D r)
  refine ⟨(P.complete D r _).1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (h.cost_bound (n := n) (Nat.le_ceil _))),fun _ _ => P.raw D r,k,?_,rejects k,?_⟩
  · rw [P.empty D r]
    exact not_congr (exists_congr fun g => View.unrestricted c e g)
  intro u L b
  have y := P.result D r
  rw [b,Goal.Matches] at y
  exact ⟨y.1,P.short D r b,fun g => by rw [y.2]; rfl⟩

end QIso.FlagRun


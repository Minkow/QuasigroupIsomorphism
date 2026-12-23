import Quasigroup.CorrectFrames
import Quasigroup.DistanceSeparate
import Quasigroup.EnergyEvent

/-! A random frame sends each primitive address uniformly over the group. The union bound uses no independence of the different addresses. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]

variable {X : Type u} [AddCommGroup X] [Module (ZMod n) X]
  {Y : Type v} [AddCommGroup Y] [Module (ZMod n) Y]
  {Z : Type w}

open Fourier Energy
variable [Fintype X] {F P : X → Z} {z : Z}

omit [NeZero n] [Module (ZMod n) X] in
theorem uniform {A : Type i} [AddCommGroup A] [Fintype A]
    (g : A →+ X) (h : Function.Surjective g) (x : X) (f : X → ℝ) :
    mean (fun y => f (x+g y)) = mean f := by
  have b (z : X) : mean (fun y => f (x+g y)) = mean (fun y => f (z+g y)) := by
    obtain ⟨a,t⟩ := h (x-z)
    apply mean_equiv (Equiv.addLeft a)
    intro y
    change f (x+g y) = f (z+g (a+y))
    rw [map_add,t,← add_assoc]
    congr 2
    abel
  calc
    _ = mean (fun z : X => mean (fun y => f (z+g y))) := by
      rw [← mean_const (A := X) (mean (fun y => f (x+g y)))]
      exact mean_congr b
    _ = _ := by
      rw [mean_comm]
      exact (mean_congr (fun y => mean_comp (Equiv.addRight (g y)) f)).trans (mean_const _)

def hit (F P : X → Z) (x : X) (B : Fin r → X) (a : Address n r) :=
  Primitive a ∧ P (x+sample a B) ≠ F (x+sample a B)

omit [NeZero n] in
theorem price (x : X) (a : Address n r) :
    density (fun B => hit F P x B a) ≤ error F P := by
  by_cases h : Primitive a
  · refine (mean_le (fun B => Energy.mono (q := P (x+sample a B) ≠ F (x+sample a B))
      (fun t : hit F P x B a => t.2))).trans_eq ?_
    exact uniform (byFrame a) (onto h) x (fun y => tag (P y ≠ F y))
  have e : density (fun B => hit F P x B a) = 0 := by
    simp [density,hit,h]
  exact e.trans_le (mass _)

def spoiled (n : ℕ) [Module (ZMod n) X] (F P : X → Z) (x : X) (B : Fin r → X) :=
  ∃ a : Address n r, hit F P x B a

theorem spoiled_le (x : X) :
    density (spoiled (r := r) n F P x) ≤ (n:ℝ)^r * error F P := by
  have b : density (spoiled (r := r) n F P x) ≤
      ∑ a : Address n r, density (fun B => hit F P x B a) :=
    (mean_le fun B => some_tag (q := hit F P x B) id).trans_eq
      (mean_sum (fun B (a : Address n r) => tag (hit F P x B a)))
  refine b.trans ((sum_le_sum (fun a _ => price (P := P) (F := F) x a)).trans_eq ?_)
  simp [Address,ZMod.card]

end QIso.Correct


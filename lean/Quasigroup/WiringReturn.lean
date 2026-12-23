import Quasigroup.WiringExit

/-! Return complete cosets for the original family by lifting only through the diagonal embedding. Neither marks nor changing the order creates extra generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
namespace Copies
variable {R : Type t} (P : R → Pattern I a) {C : R → Type w}
variable (H : Finset J) (F : Family A P C) (G : J → Family A P C)
open Numbering.Paper

def allowed (e : Changes A) := ∃ j ∈ H, agrees A P F (G j) e

theorem projected
    (u : ExitAt (slots A a) d η ζ
      (genuine (slots A a) H (colors A P F) (colors A P ∘ G))) :
    Exit A d η ζ (allowed A P H F G) := by
  apply project u
  rintro g ⟨j,m,h⟩
  exact ⟨j,m,(expands A P F (G j) g).mp h⟩

variable [Fintype I]

abbrev Program (A : I → Axis.{u}) [Fintype I] (a : ℕ) := SuiteAt (slots A a)

def result (n : ℕ) (B : Program A a) :=
  Reply.pull (copy A a) (answer (slots A a) n B)

def Routed (T d n r : ℕ) (U : J → Program A a) :=
  Planned (slots A a) H (colors A P F) (colors A P ∘ G) T d n r U

variable {A P H F G} {r : ℕ} {U : J → Program A a}
    (h : Routed A P H F G T d n r U)

include h

theorem Routed.solved :
    Solved (slots A a) H (colors A P F) (colors A P ∘ G) T d n U := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,v⟩ := h
  exact v

variable {j : J} (m : j ∈ H)
include m

theorem Routed.correct : (result A n (U j)).Correct (agrees A P F (G j)) := by
  intro g
  rw [expands]
  exact Reply.pull_correct _ (faithful A a) (h.solved.correct m) (inside A P F (G j)) g

theorem Routed.size : (result A n (U j)).number ≤ (d*T)^2 := by
  rw [result,Reply.pull_size _ (faithful A a) (h.solved.correct m) (inside A P F (G j))]
  exact h.solved.count m

end Copies
end QIso.Wiring


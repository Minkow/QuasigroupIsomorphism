import Quasigroup.WiringTable

/-! Transfer the full answer to variables indexed by a finite type, retaining the bounds on the actual independent-position suite. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
variable [Fintype I] (H : Finset J) (F : Tuple A → Z) (g : J → Tuple A → Z)
open Numbering.Paper Flatten Schreier
abbrev SuiteAt (A : I → Axis.{u}) [Fintype I] := Suite (layout A) (layout A)

def answer (n : ℕ) (l : SuiteAt A) : Reply (Changes A) :=
  Reply.pull (map A) (reply (Move.solve 1 n l))

def Solved (T d n : ℕ) (U : J → SuiteAt A) :=
  Move.Solved 1 H (table A ∘ g) (table A F) T d n U

theorem inside (e : Move (layout A) (layout A)) : e ∈ (map A).range :=
  (bijective A).2 e

variable {A H g F} {U : J → SuiteAt A} (h : Solved A H F g T d n U) {j : J} (m : j ∈ H)
include h m

theorem Solved.correct :
    (answer A n (U j)).Correct (fun e => transport A F e (g j)) := by
  intro e
  have t := Reply.pull_correct _ (bijective A).1 (h.output j m)
    (fun x _ => inside A x) e
  have b : (1 : Move (layout A) (layout A)).based (map A e) = map A e :=
    one_mul (map A e)
  dsimp only
  rw [← ordered_ok]
  simpa only [b,Function.comp_apply] using t

theorem Solved.count : (answer A n (U j)).number ≤ (d*T)^2 := by
  rw [answer,Reply.pull_size _ (bijective A).1 (h.output j m) (fun x _ => inside A x)]
  cases e : Move.solve 1 n (U j) with
  | none => exact Nat.zero_le _
  | some v =>
    obtain ⟨a,L⟩ := v
    change {x | x ∈ L}.ncard ≤ _
    rw [show {x | x ∈ L} = (L.toFinset : Set _) from Set.ext fun _ => List.mem_toFinset.symm,
      Set.ncard_coe_finset]
    exact L.toFinset_card_le.trans (h.size _ _ _ e)

end QIso.Wiring


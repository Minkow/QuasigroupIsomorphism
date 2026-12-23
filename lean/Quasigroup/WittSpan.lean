import Quasigroup.WittPick

/-! Enumerate a span by keeping distinct partial sums at every step. The size depends on the final span and does not grow with redundant input columns. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]


variable (F : Type) [Field F] [Fintype F] [Module F X]

def combinations : List X → Finset X
  | [] => {0}
  | y::l =>
    let A := combinations l
    Finset.univ.biUnion (fun a : F => A.image (fun x => a • y + x))

theorem generated (l : List X) (x : X) :
    x ∈ combinations F l ↔ x ∈ Submodule.span F {y | y ∈ l} := by
  induction l generalizing x with
  | nil => simp [combinations]
  | cons y l ih =>
    have t : {z | z ∈ y::l} = Insert.insert y {z | z ∈ l} := by
      ext z
      exact List.mem_cons
    rw [t,Submodule.mem_span_insert]
    simp only [combinations,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
    exact exists_congr fun a => exists_congr fun z => and_congr (ih z) eq_comm

theorem partial_le {l s : List X} (h : ∀ x ∈ l, x ∈ s) :
    combinations F l ⊆ combinations F s := by
  intro x u
  exact (generated _ _ _).mpr (Submodule.span_mono
    (show {z | z ∈ l} ⊆ {z | z ∈ s} from fun z m => h z m) ((generated F l x).mp u))

end QIso.Polar


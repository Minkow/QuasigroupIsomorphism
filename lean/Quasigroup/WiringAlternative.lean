import Quasigroup.WiringReturn

/-! One exit on a single original type, or complete coset answers for the whole family. The maximum multiplicity of one signed type controls the number of copies. -/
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

variable [Fintype I]

theorem alternative (ρ : Restriction.Enough d) (q : Panel.Range W T d η ζ)
    (cap : H.card ≤ 2^(prefixBits T/2)) (len : Fintype.card I * 2 * (a+1) ≤ T)
    (size : Bound A W d n η) (base : n ≤ 2^T) (sq : Squarefree n) :
    Exit A d η ζ (allowed A P H F G) ∨
      ∃ U, Routed A P H F G T d n (lengthCap η) U ∧
        ∀ j ∈ H, (result A n (U j)).Correct (agrees A P F (G j)) ∧
          (result A n (U j)).number ≤ (d*T)^2 := by
  rcases Wiring.complete (slots A a) H (colors A P F) (colors A P ∘ G) ρ q cap
    (count.trans_le len) (slots_bound A a size) base sq with v|⟨U,h⟩
  · exact Or.inl (projected A P H F G v)
  have yes : Routed A P H F G T d n (lengthCap η) U := h
  exact Or.inr ⟨U,yes,fun j m => ⟨yes.correct m,yes.size m⟩⟩

end Copies
end QIso.Wiring


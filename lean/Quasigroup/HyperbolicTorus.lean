import Quasigroup.HyperbolicPlane

/-! Two signed interchanges scale a chosen pair inversely on its two axes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
namespace Small
local notation "q" => quadraticShape K
local notation "a₀" => pos K (0 : Fin 2)
local notation "b₀" => neg K (0 : Fin 2)
local notation "a₁" => pos K (1 : Fin 2)
local notation "b₁" => neg K (1 : Fin 2)

theorem standard_two : Across q a₀ b₀ a₁ b₁ := by
  refine ⟨standard _ _,standard _ _,high_high _ _ _,?_,?_,low_low _ _ _⟩
  · rw [neg_read]
    exact Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0) (1:K)
  apply symm
  rw [neg_read]
  exact Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) (1:K)

theorem scaled {c : K} (m : c ≠ 0) : Across q a₀ b₀ (c • a₁) (c⁻¹ • b₁) := by
  have f := standard_two (K := K)
  refine ⟨f.left,⟨f.right.fst.smul _,f.right.snd.smul _,?_⟩,?_,?_,?_,?_⟩
  · rw [scale,scale',f.right.unit,mul_one]
    exact mul_inv_cancel₀ m
  · rw [scale',f.ax,mul_zero]
  · rw [scale',f.ay,mul_zero]
  · rw [scale',f.bx,mul_zero]
  rw [scale',f.by',mul_zero]

theorem torus {c : K} (m : c ≠ 0) :
    ∃ d ∈ elementaryGroup q (Fin 2), d a₁ = c • a₁ ∧ d b₁ = c⁻¹ • b₁ := by
  have f := standard_two (K := K)
  have k := scaled m
  have one : ∀ x : F K, Free q [] x := by simp [Free]
  have a := (f.short (one _) (one _) (one _) (one _)).inside
  have b := (k.short (one _) (one _) (one _) (one _)).inside
  refine ⟨k.swap*f.swap⁻¹,(elementaryGroup q (Fin 2)).mul_mem b
    ((elementaryGroup q (Fin 2)).inv_mem a),?_,?_⟩
  · change k.swap (f.swap⁻¹ a₁) = _
    rw [show f.swap⁻¹ a₁ = a₀ by apply f.swap.injective; rw [cancel,f.first],k.first]
  change k.swap (f.swap⁻¹ b₁) = _
  rw [show f.swap⁻¹ b₁ = b₀ by apply f.swap.injective; rw [cancel,f.second],k.second]

def flip_one (K : Type u) [Field K] := twist (quadraticShape K) ({1} : Set (Fin 2))

theorem flip_axes : flip_one K a₁ = b₁ ∧ flip_one K b₁ = a₁ := by
  have both (d : Fin 2) : d = 0 ∨ d = 1 := by omega
  constructor <;> ext d <;> rcases both d with rfl | rfl <;>
    simp [flip_one,pos,neg,high,low,upper,lower,quadraticShape,Pi.single]

end Small

end QIso.Hyperbolic


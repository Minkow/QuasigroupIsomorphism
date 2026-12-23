import Quasigroup.FibreSlotBound

/-! The support test for an actual ternary additive leaf. The retained implications and the permanent slot are both supplied by the recursive call. Slot models and their frequency are explicit hypotheses. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreSlot
open Glue Glue.Active Glue.Family Equiv FibreArchive
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C D : Call V a b O}
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 18500

open RowCost
variable {F D₀ : Call V 3 b O} {p d h : ℕ} [Fact p.Prime]
    {β δ : Type u} {Q : Table β} {w : Follow.Ink δ}
    {u : α → δ} {v : β → δ} {e : α ≃ β}
    (U : FibreRead.Origin D₀ Q w u v e n k) (q : FibreArchive.Path D₀ F n k)
    (m : F.Ready) (c : Chart p F.K)


theorem vanishes {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (b₁ b₂ b₃ : (m.laws c).answer (slots U q c) d) (x : Ω → F.H) (room : 3*(2*h+1) ≤ d)
    (probability : Family.rate (slots U q c) h x
      ((m.laws c).choose (slots U q c) d b₁) ((m.laws c).choose (slots U q c) d b₂)
      ((m.laws c).choose (slots U q c) d b₃)) :
    ((m.laws c).representation (slots U q c) d b₁ - 1) *
      ((m.laws c).representation (slots U q c) d b₂ - 1) *
      ((m.laws c).representation (slots U q c) d b₃ - 1) = 0 := by
  letI : Subsingleton (c.E V.zero) := (c.e _).injective.subsingleton
  exact FibreTrail.vanishes (m.laws c) (slots U q c) b₁ b₂ b₃
    (c.retains F.keep) x F.enough room probability

universe w₁ w₂ w₃
theorem test {T : Type*} [Fintype T] {A : T → Frame.Trial.{w₁,w₂,w₃}}
    (b₁ b₂ b₃ : (m.laws c).answer (slots U q c) d) (room : 3*(2*h+1) ≤ d)
    (g : Choices A → F.G) (lift : ∀ e, g e ∈ F.proj.range)
    (R : ∀ i ∈ V.active, Frame.Wish A) (price : ∀ i hi, Frame.charge (R i hi) ≤ 2^h)
    (ok : ∀ i hi, ∀ e : Choices A, works (R i hi) e →
      (slots U q c).Model i (g e*b₁.val*(g e)⁻¹) (g e*b₂.val*(g e)⁻¹) (g e*b₃.val*(g e)⁻¹)) :
    ((m.laws c).representation (slots U q c) d b₁ - 1) *
      ((m.laws c).representation (slots U q c) d b₂ - 1) *
      ((m.laws c).representation (slots U q c) d b₃ - 1) = 0 := by
  letI : Subsingleton (c.E V.zero) := (c.e _).injective.subsingleton
  exact FibreTrail.matrix_support (m.laws c) (slots U q c) b₁ b₂ b₃
    (c.retains F.keep) F.enough room g lift R price ok

end QIso.FibreSlot



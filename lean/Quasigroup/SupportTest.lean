import Quasigroup.FamilyTest
import Quasigroup.FrameTrial

/-! A quantitative interface to the matrix-factor argument. No
probability hypothesis is needed when explicit supports are supplied.
Only the geometric implication for a single slot remains. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Module Active
universe u v w t s
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a h : ℕ}
    {p : ℕ} [Fact p.Prime] {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : V.Names → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : V.Equations a (ZMod p) E}
    (U : Laws N L) (S : Slots N p)

universe x y z
variable {T : Type w} [Fintype T] {D : T → Frame.Trial.{x,y,z}}

abbrev Choices (D : T → Frame.Trial.{x,y,z}) :=
  ∀ t, {e : (D t).V ≃ₗ[(D t).k] (D t).V // LinearEquiv.det e = 1}

def realize (ω : Frame.Sample D) : Choices D :=
  fun t => ⟨(D t).special (ω t),(D t).det (ω t)⟩

def works (Q : Frame.Wish D) (e : Choices D) :=
  ∀ t, Frame.Covers (Q t).A (Q t).B (D t).frame (e t).val

theorem sampled [Fintype (Frame.Sample D)]
    (c : Choices D → G) (g f t : G) (Q : ∀ i ∈ V.active, Frame.Wish D)
    (price : ∀ i hi, Frame.charge (Q i hi) ≤ 2^h)
    (localTest : ∀ i hi, ∀ e : Choices D, works (Q i hi) e →
      S.test (c e*g*(c e)⁻¹) (c e*f*(c e)⁻¹) (c e*t*(c e)⁻¹) i) :
    rate S h (c ∘ realize) g f t := by
  intro i hi
  let R := Q i hi
  let X := univ.filter fun ω : Frame.Sample D => success S (c ∘ realize) g f t ω i
  let j : {ω // Frame.good R ω} → ↥X := fun ω =>
    ⟨ω.val,mem_filter.mpr ⟨mem_univ _,localTest i hi _ ω.property⟩⟩
  have hj : Function.Injective j := fun _ _ e => Subtype.ext (congrArg (fun x : ↥X => x.val) e)
  have size := Nat.card_le_card_of_injective j hj
  rw [Nat.card_eq_fintype_card (α := ↥X),Fintype.card_coe] at size
  rw [← Nat.card_eq_fintype_card]
  exact (Frame.chance R).trans (Nat.mul_le_mul (price i hi) size)

variable [DecidableEq α] [Subsingleton (E V.zero)]

theorem support_test (b₁ b₂ b₃ : U.answer S a) (r : Retained L) (enough : h+3 ≤ a)
    (c : Choices D → G) (Q : ∀ i ∈ V.active, Frame.Wish D)
    (price : ∀ i hi, Frame.charge (Q i hi) ≤ 2^h)
    (localTest : ∀ i hi, ∀ e : Choices D, works (Q i hi) e →
      S.test (c e*U.choose S a b₁*(c e)⁻¹) (c e*U.choose S a b₂*(c e)⁻¹)
        (c e*U.choose S a b₃*(c e)⁻¹) i) :
    (U.representation S a b₁ - 1) * (U.representation S a b₂ - 1) *
      (U.representation S a b₃ - 1) = 0 := by
  letI := Frame.distribution D
  letI : Nonempty (Frame.Sample D) := ⟨fun t => (D t).frame⟩
  exact vanishes U S _ _ _ r (c ∘ realize) enough (sampled S c _ _ _ Q price localTest)

end QIso.Glue.Family

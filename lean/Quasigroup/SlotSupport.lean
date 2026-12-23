import Quasigroup.SlotSmall
import Quasigroup.SupportTest

/-! The support test expressed on the projected group. For a
good placement, only size and special linear group data are required. -/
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
variable [DecidableEq α] [Subsingleton (E V.zero)] [∀ i, Finite (E i)]

theorem matrix_support (b₁ b₂ b₃ : U.answer S a) (r : Retained L) (enough : h+3 ≤ a)
    (c : Choices D → B) (lift : ∀ e, c e ∈ π.range)
    (Q : ∀ i ∈ V.active, Frame.Wish D)
    (price : ∀ i hi, Frame.charge (Q i hi) ≤ 2^h)
    (on_slot : ∀ i hi, ∀ e : Choices D, works (Q i hi) e →
      S.Model i (c e*b₁.val*(c e)⁻¹) (c e*b₂.val*(c e)⁻¹) (c e*b₃.val*(c e)⁻¹)) :
    (U.representation S a b₁ - 1) * (U.representation S a b₂ - 1) *
      (U.representation S a b₃ - 1) = 0 := by
  choose g hg using fun e => MonoidHom.mem_range.mp (lift e)
  apply support_test U S _ _ _ r enough g Q price
  intro i hi e w
  apply Slots.Model.test
  simp only [map_mul,map_inv,hg,U.chosen]
  exact on_slot i hi e w

end QIso.Glue.Family

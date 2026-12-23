import Quasigroup.FibreTrailTest
import Quasigroup.SlotSupport
import Quasigroup.FrameBudget

/-! A sufficient condition stated entirely on projected elements. The bound on the number of roots is independent of the input arity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreTrail
open Finset Module Gluing Glue Glue.Family Glue.Active
universe u v w t s
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a h d : ℕ}
    {p : ℕ} [Fact p.Prime] {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : V.Names → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : V.Equations a (ZMod p) E}
    (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 17000

universe x y z
variable {T : Type w} [Fintype T] {D : T → Frame.Trial.{x,y,z}}
variable [DecidableEq α] [Subsingleton (E V.zero)] [∀ i, Finite (E i)]

theorem matrix_support (b₁ b₂ b₃ : U.answer S d) (r : Retained L)
    (size : 3 ≤ a) (room : a*(2*h+1) ≤ d)
    (c : Choices D → B) (lift : ∀ e, c e ∈ π.range)
    (Q : ∀ i ∈ V.active, Frame.Wish D)
    (price : ∀ i hi, Frame.charge (Q i hi) ≤ 2^h)
    (on_slot : ∀ i hi, ∀ e : Choices D, works (Q i hi) e →
      S.Model i (c e*b₁.val*(c e)⁻¹) (c e*b₂.val*(c e)⁻¹) (c e*b₃.val*(c e)⁻¹)) :
    (U.representation S d b₁ - 1) * (U.representation S d b₂ - 1) *
      (U.representation S d b₃ - 1) = 0 := by
  choose g hg using fun e => MonoidHom.mem_range.mp (lift e)
  letI := Frame.distribution D
  letI : Nonempty (Frame.Sample D) := ⟨fun t => (D t).frame⟩
  apply vanishes U S _ _ _ r (g ∘ realize) size room
  apply sampled S g _ _ _ Q price
  intro i hi e w
  apply Slots.Model.test
  simp only [map_mul,map_inv,hg,U.chosen]
  exact on_slot i hi e w

theorem room {e c z : ℕ} (large : 18*(e*(c+2*e*c)) ≤ z) :
    3*(2*Frame.demand e c z+1) ≤ z^2+4 := by
  have h := Nat.mul_le_mul_right z large
  rw [pow_two]
  unfold Frame.demand
  rw [show (18*(e*(c+2*e*c)))*z = 6*(3*(e*(c+2*e*c))*z) by ring] at h
  omega

end QIso.FibreTrail


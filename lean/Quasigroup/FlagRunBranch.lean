import Quasigroup.FlagRunView

/-! Transport the normalized solution set back to the original group. Each proposed shift changes the target alignment. Extra shifts cannot create a false solution. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Carry Wiring Shifts FlagFrame FlagShear Short Schreier Glue
universe u v w z
variable {I : Type v} {A : I → Axis.{u}} {X : Type (max u v)} {Z : Type z}
    [MulAction (Changes A) X] [Fintype X] {d n m T a : ℕ} {η τ : ℝ}
variable [Fintype I]

structure Branch (s : View A) (c e : X → Z) (τ : ℝ) where
  flags : Atlas A
  price : ℝ
  list : Finset s.flags.stabilizer
  step : FlagBudget.Move τ s.flags.record flags.record price
  sub : flags.stabilizer ≤ s.flags.stabilizer
  count : 0 < list.card → Real.logb 2 list.card ≤ price
  covers : ∀ g, (s.board c e).Match g → ∃ f ∈ list, (f⁻¹*g).val ∈ flags.stabilizer

variable {s : View A} {c e : X → Z}
namespace Branch
variable (b : Branch s c e τ)

theorem available (h : s.flags.Divide τ (s.board c e).Match) :
    Nonempty (Branch s c e τ) := by
  obtain ⟨F,t,L,a,k,p,u⟩ := h
  exact ⟨⟨F,t,L,a,k,p,u⟩⟩

def child (i : Fin b.list.card) : View A :=
  ⟨b.flags,s.offset*(b.list.equivFin.symm i).val.val⟩

theorem whole (g : Changes A) :
    s.solution c e g ↔ ∃ i, (b.child i).solution c e g := by
  constructor
  · intro p
    have m := p.2
    obtain ⟨x,u,rfl⟩ := (s.leaves c e g).mp p
    obtain ⟨f,v,t⟩ := b.covers x u
    refine ⟨b.list.equivFin ⟨f,v⟩,?_,m⟩
    simp only [child,Equiv.symm_apply_apply,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact t
  rintro ⟨i,u,m⟩
  let p := (b.list.equivFin.symm i).val
  have q := s.flags.stabilizer.mul_mem p.property (b.sub u)
  change p.val*((s.offset*p.val)⁻¹*g) ∈ s.flags.stabilizer at q
  rw [mul_inv_rev,mul_assoc,mul_inv_cancel_left] at q
  exact ⟨q,m⟩

end Branch

end QIso.FlagRun


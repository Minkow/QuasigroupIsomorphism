import Quasigroup.FlagFrameInterval

/-! Setwise preservation and identity on one successive quotient. The inverse direction uses only finiteness of the subspace. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
variable {g f : AddAut B.V} {L U : Flat B} {x : B.V}

def Holds (U : Flat B) (g : AddAut B.V) := ∀ ⦃x⦄, x ∈ U → g x ∈ U

theorem Holds.inv (h : Holds U g) : Holds U g⁻¹ := by
  let a : U → U := fun x => ⟨g x.val,h x.property⟩
  have one : Function.Injective a := fun _ _ e =>
    Subtype.ext (g.injective (congrArg Subtype.val e))
  intro x hx
  obtain ⟨y,e⟩ := Finite.surjective_of_injective one ⟨x,hx⟩
  have t : g y.val = x := congrArg Subtype.val e
  rw [← t,AddAut.apply_inv_self]
  exact y.property

theorem Holds.mul (a : Holds U g) (b : Holds U f) : Holds U (g*f) := fun _ h => a (b h)

namespace Slice
variable {D : Slice B}

structure Stable (D : Slice B) (g : AddAut B.V) : Prop where
  lower : Holds D.lo g
  upper : Holds D.hi g

def Quiet (D : Slice B) (g : AddAut B.V) := ∀ ⦃x⦄, x ∈ D.hi → g x-x ∈ D.lo

theorem Stable.inv (h : D.Stable g) : D.Stable g⁻¹ := ⟨h.lower.inv,h.upper.inv⟩

theorem Stable.mul (a : D.Stable g) (b : D.Stable f) : D.Stable (g*f) :=
  ⟨a.lower.mul b.lower,a.upper.mul b.upper⟩

theorem Quiet.stable (h : D.Quiet g) : D.Stable g := by
  constructor
  · intro x m
    simpa only [sub_add_cancel] using D.lo.add_mem (h (D.lt.le m)) m
  intro x m
  simpa only [sub_add_cancel] using D.hi.add_mem (D.lt.le (h m)) m

theorem Quiet.inv (h : D.Quiet g) : D.Quiet g⁻¹ := by
  intro x m
  have v := D.lo.neg_mem (h (h.stable.inv.upper m))
  rw [neg_sub,show g (g⁻¹ x) = x from g.apply_symm_apply x] at v
  exact v

theorem Quiet.mul (a : D.Quiet g) (b : D.Quiet f) : D.Quiet (g*f) := by
  intro x m
  have t := D.lo.add_mem (a (b.stable.upper m)) (b m)
  rw [sub_add_sub_cancel] at t
  exact t

theorem quiet_one (D : Slice B) : D.Quiet 1 := by
  intro x _
  change x-x ∈ D.lo
  simp

end Slice

end QIso.FlagFrame


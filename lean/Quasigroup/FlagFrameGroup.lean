import Quasigroup.FlagFrameBoundary

/-! The flag group preserves all boundaries and acts identically on each locked quotient. Different active intervals need not have the same dimension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
variable {g f : AddAut B.V} {L U : Flat B} {x : B.V}
variable {V W : Flat B}
variable {a b : Mark B} {r l : Row B}

structure Allows (a : Mark B) (g : AddAut B.V) : Prop where
  stable : a.slot.Stable g
  fixed : a.live = false → a.slot.Quiet g

theorem allows_of_quiet (t : a.slot.Quiet g) : Allows a g := ⟨t.stable,fun _ => t⟩

theorem active_iff {D : Slice B} : Allows ⟨D,true⟩ g ↔ D.Stable g :=
  ⟨Allows.stable,fun v => ⟨v,by simp⟩⟩

theorem fixed_iff {D : Slice B} : Allows ⟨D,false⟩ g ↔ D.Quiet g :=
  ⟨fun v => v.fixed rfl,fun v => allows_of_quiet v⟩

theorem Allows.inv (h : Allows a g) : Allows a g⁻¹ :=
  ⟨h.stable.inv,fun v => (h.fixed v).inv⟩

theorem Allows.mul (t : Allows a f) (h : Allows a g) : Allows a (f*g) :=
  ⟨t.stable.mul h.stable,fun v => (t.fixed v).mul (h.fixed v)⟩

def accepts (r : Row B) (g : AddAut B.V) := ∀ a ∈ r, Allows a g

theorem accepts_single : accepts [a] g ↔ Allows a g := by simp [accepts]

theorem accepts_pair : accepts [a,b] g ↔ Allows a g ∧ Allows b g := by simp [accepts]

theorem accepts_append : accepts (l++r) g ↔ accepts l g ∧ accepts r g := by
  simp only [accepts,List.forall_mem_append]

theorem quiet_adjust (u : a.slot.Quiet f) : Allows a (f⁻¹*g) ↔ Allows a g :=
  ⟨fun v => by simpa only [mul_inv_cancel_left] using (allows_of_quiet u).mul v,
    fun v => (allows_of_quiet u.inv).mul v⟩

def group (r : Row B) : Subgroup (AddAut B.V) where
  carrier := {g | accepts r g}
  one_mem' := fun _ _ => allows_of_quiet (Slice.quiet_one _)
  mul_mem' := fun t u a m => (t a m).mul (u a m)
  inv_mem' := fun t a m => (t a m).inv

theorem preserves_edge {F : Flag B} (v : g ∈ group F.entries) (j : ℕ) :
    Holds (edge ⊥ F.entries j) g := by
  refine edge_preserved ?_ (fun a m => (v a m).stable) j
  intro x m
  simpa only [Submodule.mem_bot,map_eq_zero_iff _ g.injective] using m

end QIso.FlagFrame


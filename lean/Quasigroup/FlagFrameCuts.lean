import Quasigroup.FlagFrameCharges

/-! Three restrictions of a quotient action. The same preimage cut gives a subspace stabilizer, pointwise fixing on the lower block, or a prescribed identity on the upper block. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
variable {g f : AddAut B.V} {L U : Flat B} {x : B.V}
namespace Slice
variable {D : Slice B}
variable {Y : AddSubgroup D.axis.V}

def Keeps (Y : AddSubgroup D.axis.V) (a : AddAut D.axis.V) := ∀ y ∈ Y, a y ∈ Y
def Fixes (Y : AddSubgroup D.axis.V) (a : AddAut D.axis.V) := ∀ y ∈ Y, a y = y
def Rigid (Y : AddSubgroup D.axis.V) (a : AddAut D.axis.V) := ∀ y, a y - y ∈ Y

variable (h : D.Stable g)

theorem preserves : Holds (D.pre Y) g ↔ Keeps Y (motion h) := by
  constructor
  · intro t y m
    have u := t ((D.mem _ _).mpr ⟨D.write_in y,by rwa [read_write]⟩)
    exact ((D.mem _ _).mp u).2
  intro t x m
  obtain ⟨u,v⟩ := (D.mem _ _).mp m
  exact (D.mem _ _).mpr ⟨h.upper u,(read_motion h u) ▸ t _ v⟩

theorem fixes_lower (nz : ⊥ < Y) : (D.low nz).Quiet g ↔ Fixes Y (motion h) := by
  constructor
  · intro t y m
    have e := D.vanishes (t ((D.mem _ _).mpr ⟨D.write_in y,by rwa [read_write]⟩))
    rw [map_sub,read_write,sub_eq_zero] at e
    exact e
  intro t x m
  obtain ⟨u,v⟩ := (D.mem _ _).mp m
  change g x-x ∈ D.lo
  rw [← D.read_zero (D.hi.sub_mem (h.upper u) u),map_sub,← read_motion h u,t _ v,sub_self]

theorem fixes_upper (ne : Y < ⊤) : (D.high ne).Quiet g ↔ Rigid Y (motion h) := by
  constructor
  · intro t y
    have e := ((D.mem _ _).mp (t (D.write_in y))).2
    rw [map_sub,read_write] at e
    exact e
  intro t x u
  change g x-x ∈ D.pre Y
  rw [mem,map_sub,← read_motion h u]
  exact ⟨D.hi.sub_mem (h.upper u) u,t _⟩

theorem fixes_all : D.Quiet g ↔ Fixes ⊤ (motion h) := by
  rw [← motion_fixed h]
  exact ⟨fun e x _ => by rw [e]; rfl, fun v => AddEquiv.ext fun x => v _ (AddSubgroup.mem_top x)⟩

theorem rigid_all : D.Quiet g ↔ Rigid ⊥ (motion h) := by
  simp only [Rigid,AddSubgroup.mem_bot,sub_eq_zero]
  rw [← motion_fixed h]
  exact ⟨fun e x => by rw [e]; rfl,fun v => AddEquiv.ext v⟩

end Slice

end QIso.FlagFrame


import Quasigroup.FlagFrameGroup

/-! The active diagonal is read on the actual quotient spaces. Keeping the row number in each active index avoids identifying two isomorphic occurrences. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
open Finset
variable {I : Type v} {A : I → Axis.{u}}

abbrev Atlas (A : I → Axis.{u}) := ∀ i, Flag (A i)
namespace Atlas
variable (F : Atlas A)

def active (i : I) := (F i).entries.toFinset.filter (fun a => a.live = true)
abbrev Key := Σ i, ↥(F.active i)
def block (j : F.Key) := j.2.val.slot.axis

theorem key_mem (j : F.Key) : j.2.val ∈ (F j.1).entries :=
  List.mem_toFinset.mp ((mem_filter.mp j.2.property).1)

theorem key_live (j : F.Key) : j.2.val.live = true := (mem_filter.mp j.2.property).2

def stabilizer : Subgroup (Changes A) where
  carrier := {g | ∀ i, g i ∈ group (F i).entries}
  one_mem' := fun _ => (group _).one_mem
  mul_mem' h k i := (group _).mul_mem (h i) (k i)
  inv_mem' h i := (group _).inv_mem (h i)

theorem member (g : Changes A) :
    g ∈ F.stabilizer ↔ ∀ i, accepts (F i).entries (g i) := Iff.rfl

def diagonal : F.stabilizer →* Changes F.block where
  toFun g j := Slice.motion ((F.member g.val).mp g.property j.1 _ (F.key_mem j)).stable
  map_one' := funext fun _ => (Slice.motion_fixed _).mpr (Slice.quiet_one _)
  map_mul' _ _ := funext fun _ => Slice.motion_mul _ _

theorem trivial (g : F.stabilizer) (j : F.Key) :
    F.diagonal g j = 1 ↔ j.2.val.slot.Quiet (g.val j.1) :=
  Slice.motion_fixed ((F.member g.val).mp g.property j.1 _ (F.key_mem j)).stable

theorem kernel (g : F.stabilizer) :
    g ∈ F.diagonal.ker ↔ ∀ i, ∀ a ∈ (F i).entries, a.slot.Quiet (g.val i) := by
  rw [MonoidHom.mem_ker,funext_iff]
  constructor
  · intro h i a m
    by_cases w : a.live = true
    · let j : F.Key := ⟨i,a,mem_filter.mpr ⟨List.mem_toFinset.mpr m,w⟩⟩
      exact (F.trivial g j).mp (h j)
    exact ((F.member _).mp g.property i a m).fixed (by simpa using w)
  exact fun h j => (F.trivial g j).mpr (h j.1 _ (F.key_mem j))

instance finite_stabilizer [Fintype I] : Finite F.stabilizer :=
  letI := Wiring.finite A
  inferInstance

end Atlas

end QIso.FlagFrame


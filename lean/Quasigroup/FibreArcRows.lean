import Quasigroup.FibreArcStep
import Quasigroup.BatchSliceScan
import Quasigroup.TestModel

/-! The row scanner reads the original Boolean test. To recover its homogeneous version, it checks right differences in a single row. Multiplication order matters here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArc
open Consistency Glue Glue.Active Finset
universe u v w t r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I} {A : System K strip}
    {G : Type t} [Group G] {H : Type r} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 18000
variable (F : SimpleBuild K) 
open Glue.Active.System

abbrev Row (K : I → Type v) (strip : J → Finset I) := ∀ j, Tuple K (strip j) → Bool

def Accurate (W : Row K strip) (A : System K strip) (b : Offsets K strip) :=
  ∀ j x, W j x = true ↔ x ∈ coset (b j) (A.rows j)

def direct (D : Extension K π) (q : BatchSlice.Test B) (strip : J → Finset I) (g : H) :
    Row K strip := fun j x => q.run (g * D.shift (extend (strip j) x)) j

theorem direct_iff (m : Model D B A) (q : BatchSlice.Test B) (g : H) :
    Accurate (direct D q strip g) A (m.offset g) := by
  intro j x
  rw [direct,q.ok,m.fixed,extended]

variable [∀ i, Finite (K i)]
def diffs (W : Row K strip) : Row K strip := fun j x =>
  (BatchSlice.list (Tuple K (strip j))).any fun y => W j y && W j (y*x)

theorem homogeneous {W : Row K strip} {b : Offsets K strip} (t : Accurate W A b) :
    Accurate (diffs W) A 1 := by
  intro j x
  simp only [diffs,List.any_eq_true,Bool.and_eq_true,t _ _]
  change _ ↔ (1 : Tuple K (strip j))⁻¹ * x ∈ A.rows j
  rw [inv_one,one_mul]
  constructor
  · rintro ⟨y,_,hy,hyx⟩
    change (b j)⁻¹ * y ∈ A.rows j at hy
    change (b j)⁻¹ * (y*x) ∈ A.rows j at hyx
    rw [←mul_assoc] at hyx
    simpa only [inv_mul_cancel_left] using
      (A.rows j).mul_mem ((A.rows j).inv_mem hy) hyx
  · intro e
    refine ⟨b j,BatchSlice.present _,?_,?_⟩
    · exact mem_coset.mpr ⟨_,(A.rows j).one_mem,mul_one _⟩
    · exact mem_coset.mpr ⟨_,e,rfl⟩

end QIso.FibreArc


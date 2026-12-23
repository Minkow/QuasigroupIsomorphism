import Quasigroup.FibreActionSift
import Quasigroup.FibreActionWidth

/-! Use a generator table both for the common projection and for the quotient at a proper split. Both table domains have degree at most twice the parent budget. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Family.Call V a b O}
namespace Display
variable (A : Display C) (m : C.Ready) (f : C.A.Full)
variable {X : Type u} (t : FibrePass.Input C X n k)

def sectionMap : FibreLift.Section C.proj :=
  A.base.sectionMap A.full C.proj t.keys A.based A.faithful t.generate

def right : BatchProbe.Lift (A.cut m f) where
  pick := ((A.top m f).full.table A.full (A.cut m f).q t.keys).back
  valid := fun y => (A.top m f).full.returns A.full _ t.keys
    (A.top m f).faithful A.faithful t.generate y ((A.cut m f).L.onto y)

theorem section_degree : A.base.degree + A.full.degree ≤ 2*A.width := by
  have q := A.covers
  have g := A.degree
  omega

theorem right_degree : (A.top m f).full.degree + A.full.degree ≤ 2*A.width := by
  have y : (A.top m f).full.degree ≤ A.full.degree := by
    rw [degree,degree]
    exact Nat.add_le_add_left (A.upper_degree m f) _
  have q := A.covers
  omega
end Display
end QIso.FibreAction


import Quasigroup.FibreActionLift

/-! Carry a degree bound as an invariant of every recursive call. In particular the restriction to the returned quotient subgroup does not require a regular action on that group. -/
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
variable {M : ℕ}
structure Frame (C : Family.Call V a b O) (M : ℕ) where
  A : Display C
  paid : A.width ≤ M

namespace Frame
variable (D : Frame C M)

def first (p : C.BasePass) : Frame p.next M :=
  ⟨D.A.first p,(D.A.first_width p).trans_le D.paid⟩

def unary (p : C.UnaryPass) (bad : ¬C.A.Full) : Frame p.next M :=
  ⟨D.A.unary p,(D.A.unary_width p bad).trans D.paid⟩

variable (m : C.Ready) (f : C.A.Full) (pos : 1 < C.activeSize) (proper : ¬entire C.K)

def top : Frame (D.A.cut m f).top M :=
  ⟨D.A.top m f,(D.A.top_width m f pos proper).trans D.paid⟩

def bottom (r : C.H) (h : (D.A.cut m f).top.ok ((D.A.cut m f).q r)) :
    Frame ((D.A.cut m f).bottom r h) M :=
  ⟨D.A.bottom m f r h,(D.A.bottom_width m f pos proper r h).trans D.paid⟩

theorem joined : D.A.base.degree + D.A.full.degree ≤ 2*M :=
  D.A.section_degree.trans (Nat.mul_le_mul_left _ D.paid)

theorem split : (D.A.top m f).full.degree + D.A.full.degree ≤ 2*M :=
  (D.A.right_degree m f).trans (Nat.mul_le_mul_left _ D.paid)
end Frame
end QIso.FibreAction


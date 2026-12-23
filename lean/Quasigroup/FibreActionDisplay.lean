import Quasigroup.FibreActionFaithful

/-! Lift a base action and attach one auxiliary action. Both restrictions inherit the same labels even when the kernel coordinates shrink. -/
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
structure Display (C : Family.Call V a b O) where
  base : Board C.G
  aux : Board C.H
  based : base.Based
  detects : Detects C.D aux

namespace Display
variable (A : Display C)

def full := A.base.join A.aux C.proj

theorem faithful : A.full.Based :=
  joint _ _ _ A.based A.detects

def first (p : C.BasePass) : Display p.next where
  base := A.base
  aux := A.aux.pull p.s.W.subtype
  based := A.based
  detects i := by
    obtain ⟨y,t⟩ := A.detects i
    exact ⟨y,fun x => t x⟩

def unary (p : C.UnaryPass) : Display p.next where
  base := A.base
  aux := A.aux.pull p.s.W.subtype
  based := A.based
  detects i := by
    obtain ⟨y,t⟩ := A.detects i
    refine ⟨y,fun x => (t (product C.A.emb x)).trans ?_⟩
    exact ⟨fun h => Subtype.ext h,fun h => congrArg (fun z : C.A.unary i => z.val) h⟩
end Display
end QIso.FibreAction


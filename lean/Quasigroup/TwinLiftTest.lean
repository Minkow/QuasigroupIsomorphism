import Quasigroup.TwinCore
import Quasigroup.ProjectionBijective

/-! Two tests on kernel lists decide liftability. The inverse of the first projection is evaluated by the computed table. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {m n L k : ℕ}


open Separation
variable {J : Type i} [Group J] {T : Pair G A B}
namespace Pair

namespace Core
variable (C : T.Core J) (p : Quasi A) (q : Quasi B) (bad : ¬ T.Full)
  {u : Mixed.Input J} (D : Mixed.Projection u C.X) (E : Mixed.Projection u C.Y)

abbrev Lift := {e : A ≃* B // Lifts (graphMap p q bad) e}

def free : Bool := D.trivialKernel && E.trivialKernel

def restore (h : C.free D E = true) : Lift p q bad := by
  rw [free,Bool.and_eq_true] at h
  let e := D.inverse C.left h.1
  let f := E.inverse C.right h.2
  refine ⟨e.symm.trans f,C.lifts_of p q bad ?_⟩
  intro g
  change f (e.symm (e g)) = C.Y g
  rw [e.symm_apply_apply]
  rfl

include p q bad in
theorem free_iff : C.free D E = true ↔ Nonempty (Lift p q bad) := by
  refine ⟨fun h => ⟨C.restore p q bad D E h⟩,?_⟩
  rintro ⟨⟨e,h⟩⟩
  rw [free,Bool.and_eq_true,D.trivial_iff,E.trivial_iff]
  exact C.mono p q bad h

end Core
end Pair

end QIso.Twins

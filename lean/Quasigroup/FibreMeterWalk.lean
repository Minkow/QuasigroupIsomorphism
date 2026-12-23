import Quasigroup.FibreMeterCache
import Quasigroup.FibreMeterPivot

/-! Charge the initial table even on an early rejection. Conditional on having anchors, the record search uses the stored tests for equality and the measured procedures at pivots and leaves. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeter
open Short Schreier Glue Records FibreLink
universe u
variable {G I J : Type u} [Group G]
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 370000
variable [Finite I] [Finite J] {r : Rate} {l : Limits}
    {R : FibreLink.Matrix G I J} (T : Item G I J r) (S : List G)
variable [Finite G] (h : R.Sound (erase T)) (cap : l.Bounds G I J)
    (colors : Colors G r l.slots) (A : FibreAction.Board G) (based : A.Based)
    (support : R.Supported S) (U : Cache T S)

theorem erases (a : R.Anchors) (d : DecidableEq a.relation.Class) :
    letI := d
    (play T S colors a).run = (Matrix.walk (erase T) h cap colors.palette 1 S a).run := by
  letI := d
  exact plays T S colors a h cap

def walk : r.Ledger G := by
  let f := Matrix.read U.raw
  have v : ∀ i j, (reply (f i j)).Correct
      (fun g => g ∈ coset 1 (groupOf S) ∧ R.edge i j g) := by
    intro i j
    dsimp only [f]
    rw [U.eq,Matrix.stored]
    exact h 1 S i j
  by_cases b : Matrix.ready f = true
  · let a := Matrix.extract f v b
    have valid : ∀ i j, (reply (Matrix.read U.raw i j)).Correct (R.edge i j) := by
      rw [U.eq]
      exact Matrix.complete (erase T) S h support
    letI := a.equality (member A) (member_iff A based) U.raw valid
    exact play T S colors a
  exact NameBoard.Ledger.empty _ _ _ _

theorem same :
    (walk T S h colors A based support U).run =
      (Matrix.solve (erase T) h cap colors.palette S
        (member A) (member_iff A based) support).run := by
  rcases U with ⟨raw,L,e,count⟩
  subst raw
  unfold walk Matrix.solve
  dsimp only
  split
  · exact erases T S h cap colors _ _
  rfl

end QIso.FibreMeter


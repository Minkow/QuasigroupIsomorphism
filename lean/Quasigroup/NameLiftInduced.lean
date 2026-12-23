import Quasigroup.NameLiftLookup
import Quasigroup.NameCacheWrite
import Quasigroup.NameLiftOperations

/-! A returned subcoset acts on the new names. The three-parameter law follows from the old one and injectivity of the target rows, without a lift to point isomorphisms. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameLift
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard
universe u v w t
variable {G : Type u} [Group G] {I J X Y Z W : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 320000
variable {b : Range G}

namespace Range.Way
variable (F : b.Way X Y) (A : Rows I X) (B : Rows J Y)
  [Fintype I] [Fintype J]

def aligns (g : G) := F.Good (A.Preserves B) g

variable {r : Range G} (all : ∀ g, r.has g → F.aligns A B g)

def induced : r.Way I J where
  map g p := NameCache.freeze (A.decode B _ (all g p).choose_spec)
  triple := by
    intro g h k l p q s u d i
    simp only [NameCache.freeze_eq]
    let K := F.restrict (a := r) (fun m z => (all m z).choose)
    let t := fun m z => A.decode B (K.map m z) (all m z).choose_spec
    have m (y : G) (z : r.has y) (a : I) :
        Move (K.map y z) (A.row a) (B.row (t y z a)) := A.fitted B _ _ a
    apply B.inj
    refine (m l u i).unique ?_
    intro x
    rw [K.triple p q s u d]
    apply (m k s i x).trans
    have e := (m h q ((t h q).symm (t k s i))).symm (K.map k s x)
    rw [apply_symm_apply] at e
    exact e.trans (m g p _ _)

theorem induced_iff {g : G} (p : r.has g) (q : b.has g) (i : I) (j : J) :
    (F.induced A B all).map g p i = j ↔
      Move (F.map g q) (A.row i) (B.row j) := by
  simp only [induced,NameCache.freeze_eq]
  constructor
  · rintro rfl
    exact A.fitted B _ (all _ p).choose_spec _
  exact A.identity B _ (all _ p).choose_spec i j
end Range.Way

end QIso.NameLift


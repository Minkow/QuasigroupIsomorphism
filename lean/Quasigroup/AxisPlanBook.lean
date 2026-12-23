import Quasigroup.GridPanelTrimmed
import Quasigroup.AxisProductProgram
import Quasigroup.AxisProductIndex

/-! Use the chosen row plans to define a single test design. Matching a prime only transports the corresponding panel along an equality. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisPlan
open AxisProduct SliceLift GridPanel CentralOrbit Separation Parabolic
universe u v w
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {pn : ι → ℕ} [∀ i, Fact (pn i).Prime]
    {a b m p N : ℕ} {k : ι → ℕ} {large : 256*(b+1)^3 < a}
    (d : Chart π pn a b)
    (A : ∀ i, Plan (roof π a i) (pn i) a b (k i) large)
set_option maxHeartbeats 1520000
set_option synthInstance.maxHeartbeats 208000
set_option synthInstance.maxSize 12000

def design : Design π pn a b := ⟨d,fun i => (A i).data⟩

def active (i : ι) (e : pn i = p) [Fact p.Prime] :
    Panel p (A i).H Side (k i ^ 4) := by
  subst p
  exact (A i).dirs

variable [Fact p.Prime]

def one (i : ι) (e : pn i = p) (t : Fin 3) :=
  (slot (design d A).data large i e).comp (place p (width a) t)

theorem used (i : ι) (e : pn i = p) (t : Fin 3) (j : Side) :
    (active A i e).a t j ∈ ((roof π a i).comp (one d A i e t)).range := by
  subst p
  exact (A i).used t j

def take (i : Match pn p) (t : Fin 3) (j : Side) :=
  (used d A i.val i.property t j).choose

def label (i : Match pn p) (t : Fin 3) (j : Side) :=
  one d A i.val i.property t (take d A i t j)

theorem shows (i : Match pn p) (t : Fin 3) (j : Side) :
    roof π a i.val (label d A i t j) = (active A i.val i.property).a t j :=
  (used d A i.val i.property t j).choose_spec

end QIso.AxisPlan


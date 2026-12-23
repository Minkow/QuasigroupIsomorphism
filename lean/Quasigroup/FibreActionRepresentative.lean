import Quasigroup.FibreActionLocate

/-! The first old label in an orbit is a deterministic representative relative to the supplied ordering. Its old number distinguishes the new labels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable (B : Board H) (N : Subgroup H)
open Short
variable (L : List H) (p : groupOf L = N)
def seek (z : Classes B N) :=
  B.labels.entries.find? (fun x => same B N L p (name B N x) z)

theorem present (z : Classes B N) : (seek B N L p z).isSome := by
  obtain ⟨x,rfl⟩ := onto B N z
  exact List.find?_isSome.mpr ⟨x,B.labels.all x,(same_iff B N L p _ _).mpr rfl⟩

def agent (z : Classes B N) := (seek B N L p z).get (present B N L p z)

theorem represents (z : Classes B N) : name B N (agent B N L p z) = z := by
  have e : seek B N L p z = some (agent B N L p z) :=
    (Option.some_get (present B N L p z)).symm
  unfold seek at e
  have h := List.find?_some e
  exact (same_iff B N L p _ _).mp h

def rawKey (z : Classes B N) := B.index.key (agent B N L p z)

theorem separate : Function.Injective (rawKey B N L p) :=
  fun x y e => (represents B N L p x).symm.trans
    ((congrArg (name B N) (B.index.unique e)).trans (represents B N L p y))
end QIso.FibreAction


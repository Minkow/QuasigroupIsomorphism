import Quasigroup.PhaseScanCodes
import Quasigroup.PhaseScanFiber

/-! Each key models a unique abstract character row, and every row has a unique key. Only this semantic identification mentions the arbitrary quotient origin. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

variable {A : Type w} [AddCommGroup A] [AddAction A X]
    {d : Shifts.Normalizer G A X} (r : d.Represents (groupOf S))
variable [DecidableEq X] [Fintype X]
open FlagScan
variable {B : Deck X}
include r

def Models (S : List G) (a : Key X n) (i : Row A X (ZMod n)) : Prop :=
  i.pos = name A a.1 ∧ encode a.1 S i.value = a.2

theorem unique_row (a : Index n B S) : ∃! i : Row A X (ZMod n), Models S a.val i :=
  decode r (key_mem.mp a.property).2

theorem unique_key (B : Deck X) (i : Row A X (ZMod n)) :
    ∃! a : Index n B S, Models S a.val i := by
  let x := base B S (origin i.pos)
  have t := belongs B S (origin i.pos)
  have e : i.pos = name A x := (origin_name _).symm.trans ((on_orbit r).mp t).symm
  have m : (x,encode x S i.value) ∈ keys n B S :=
    key_mem.mpr ⟨same t,accepted r i e⟩
  refine ⟨⟨_,m⟩,⟨e,rfl⟩,?_⟩
  rintro a ⟨ha,v⟩
  have j : a.val.1 ∈ orbit S x := (on_orbit r).mpr (ha.symm.trans e)
  have eq : a.val.1 = x :=
    (key_mem.mp a.property).1.symm.trans ((same j).trans (same t))
  exact Subtype.ext (Prod.ext eq (v.symm.trans (congrArg (fun y => encode y S i.value) eq)))

noncomputable def model (r : d.Represents (groupOf S)) (n : ℕ) [NeZero n] (B : Deck X) :
    Index n B S ≃ Row A X (ZMod n) := by
  let f := fun a : Index n B S => (unique_row r a).exists.choose
  have ok (a : Index n B S) : Models S a.val (f a) := (unique_row r a).exists.choose_spec
  refine Equiv.ofBijective f ⟨fun a b h => (unique_key r B (f b)).unique (h ▸ ok a) (ok b),?_⟩
  intro i
  obtain ⟨a,h,_⟩ := unique_key r B i
  exact ⟨a,(unique_row r a).unique (ok a) h⟩

theorem models (a : Index n B S) : Models S a.val (model r n B a) :=
  (unique_row r a).exists.choose_spec

end QIso.PhaseScan


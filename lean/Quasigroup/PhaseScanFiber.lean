import Quasigroup.PhaseScanRecover
import Quasigroup.PhaseScanSize
import Quasigroup.RowCount

/-! Bijection with the character rows over a single orbit. A splitting modulus is only needed for the equality of cardinalities with the orbit. -/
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
include r

theorem accepted (i : Row A X (ZMod n)) (hi : i.pos = name A x) :
    encode x S i.value ∈ scan n x S :=
  correct.mpr ⟨by simp [encode],i.value,from_row r i hi⟩

theorem decode {L : List (ZMod n)} (m : L ∈ scan n x S) :
    ∃! i : Row A X (ZMod n), i.pos = name A x ∧ encode x S i.value = L := by
  obtain ⟨e,f,h⟩ := correct.mp m
  obtain ⟨i,u,v⟩ := recover r e h
  exact ⟨i,⟨u,v⟩,fun j t => distinguish r t.1 u (t.2.trans v.symm)⟩

noncomputable def fiber (r : d.Represents (groupOf S)) (x : X) (n : ℕ) [NeZero n] :
    {i : Row A X (ZMod n) // i.pos = name A x} ≃ ↥(scan n x S) :=
  Equiv.ofBijective (fun i => ⟨encode x S i.val.value,accepted r i.val i.property⟩)
    ⟨fun i j h => Subtype.ext (distinguish r i.property j.property (congrArg Subtype.val h)),
      fun L => by
        obtain ⟨i,⟨hi,e⟩,_⟩ := decode r L.property
        exact ⟨⟨i,hi⟩,Subtype.ext e⟩⟩

theorem exact_count [Finite A] [Module (ZMod n) A] :
    (scan n x S).card = Nat.card ↥(orbit S x) := by
  have u : orbit S x = {y | name A y = name A x} := Set.ext fun _ => on_orbit r
  rw [u]
  change _ = Nat.card {y : X // name A y = name A x}
  rw [←Row.local_count (n := n) (name A x),Nat.card_congr (fiber r x n),Nat.card_eq_fintype_card,
    Fintype.card_coe]

end QIso.PhaseScan


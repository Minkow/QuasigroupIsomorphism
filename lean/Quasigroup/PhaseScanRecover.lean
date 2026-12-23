import Quasigroup.PhaseScanTranslation

/-! A consistent potential recovers an actual character by differencing at the selected origin. This works for every modulus including nonsplitting moduli. -/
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
include r

omit [NeZero n] in
theorem recover {f : X → ZMod n} (e : S.length = L.length) (h : Compatible x S L f) :
    ∃ i : Row A X (ZMod n), i.pos = name A x ∧ encode x S i.value = L := by
  let w : A →+ ZMod n := {
    toFun a := f (a +ᵥ x) - f x
    map_zero' := by rw [zero_vadd,sub_self]
    map_add' a b := by rw [add_vadd,by_addition r e h a (own x b),add_sub_assoc] }
  have ok : AddAction.stabilizer A (origin (name A x)) ≤ w.ker := by
    intro a ha
    change f (a +ᵥ x)-f x = 0
    rw [(translated _ rfl a).mpr (AddAction.mem_stabilizer_iff.mp ha),sub_self]
  let i : Row A X (ZMod n) := ⟨name A x,w,ok⟩
  refine ⟨i,rfl,Eq.trans ?_ (h.increments e)⟩
  apply List.map_congr_left
  intro g hg
  obtain ⟨a,t⟩ := r.sound g (subset_closure hg)
  rw [t.2,i.shift (x := x) rfl,add_sub_cancel_right]
  rfl

omit [NeZero n] in
theorem distinguish [DecidableEq X] [Fintype X] {i j : Row A X (ZMod n)}
    (hi : i.pos = name A x) (hj : j.pos = name A x)
    (e : encode x S i.value = encode x S j.value) : i = j := by
  refine Row.ext (hi.trans hj.symm) fun a => ?_
  have v : a +ᵥ x ∈ orbit S x := (on_orbit r).mpr (own x a)
  have u := (from_row r i hi).agree (by simp [encode]) v
  have w := (from_row r j hj).agree (by simp [encode]) v
  rw [i.shift hi.symm,add_sub_cancel_right,e,w,j.shift hj.symm,add_sub_cancel_right] at u
  exact u.symm

end QIso.PhaseScan


import Quasigroup.PhaseScanValues

/-! Completeness of the stabilizer test and uniqueness of the normalized phases on the orbit. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

attribute [local instance] move
variable [DecidableEq X] [Fintype X]

omit [NeZero n] in
theorem Stays.compatible (h : Stays x S L) (e : S.length = L.length) :
    Compatible x S L (values x S L) := by
  intro p hp y hy
  obtain ⟨q,m,rfl⟩ := reach e hy
  have t := h.value ((groupOf (marks S L)).mul_mem (subset_closure hp) m)
  change values x S L ((p.1*q.1) • x) = p.2.toAdd + q.2.toAdd at t
  rw [mul_smul] at t
  rw [t,h.value m]

omit [NeZero n] in
theorem fits_iff (e : S.length = L.length) : Fits x S L ↔ test x S L = true :=
  ⟨fun h => test_iff.mpr h.stays, fun h => ⟨e,_,(test_iff.mp h).compatible e⟩⟩

omit [NeZero n] in
theorem Compatible.agree {f : X → ZMod n} (h : Compatible x S L f)
    (e : S.length = L.length) {y : X} (hy : y ∈ orbit S x) :
    values x S L y = f y - f x := by
  have b : Fits x S L := ⟨e,f,h⟩
  obtain ⟨p,m,rfl⟩ := reach e hy
  rw [b.stays.value m,h.word e m _ (start S x),add_sub_cancel_right]

end QIso.PhaseScan


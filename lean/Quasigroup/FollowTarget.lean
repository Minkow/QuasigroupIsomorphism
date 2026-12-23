import Quasigroup.FollowGap
import Quasigroup.FollowAbsorb
import Quasigroup.TicketGuard
import Quasigroup.TicketSource

/-! Build the target orbit data from independently testable slow-growth and old-size conditions. The matching itself is needed only in the proof. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable {β : Type v} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {H : Stage P} {K : Stage Q} {z : ℕ}

open Geometry.ZScale
structure ReadyFor (H : Stage P) (K : Stage Q) (z : ℕ) : Prop where
  slow : K.Slow z
  old : H.S.card = K.S.card

namespace ReadyFor

def data (c : ReadyFor H K z) : OrbitData Q K.Orbits (bound z) H.S.card where
  index := K.index
  root := K.root
  positive := H.positive
  low i := c.old.trans_le (K.low i)
  high i := (c.slow.high i).trans_eq (congrArg (bound z * ·) c.old.symm)
  prod := (Stage.data c.slow).prod
  left := (Stage.data c.slow).left
  right := (Stage.data c.slow).right

theorem given (h : H.Slow z) (j : H.Arrow K) : ReadyFor H K z :=
  ⟨j.slow h,j.card⟩

omit [Fintype α] in
theorem valid (c : ReadyFor H K z) : c.data.Valid := by
  have e : c.data.known = ↑K.S := Set.ext K.root_iff
  exact ⟨by rw [e]; exact K.closed,by rw [e,Set.ncard_coe_finset,c.old]⟩

end ReadyFor

end QIso.Follow


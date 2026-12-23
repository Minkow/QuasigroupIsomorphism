import Quasigroup.KnownBoardRefine

/-! The logical choice version needs a cover and one witness per input generator. It no longer uses a generating list obtained by enumerating the whole joint group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}

variable [Finite G] [MulAction G α] [Finite α] (V : List α) (ok : Sims.Base (⊤ : Subgroup G) V)
    (S : List G) (gen : groupOf S = ⊤) (h : Funded G l n c ε)

def chooseSupply : Supply G l n c ε :=
  refineSupply h.choose h.choose_spec.1 h.choose_spec.2.1 V ok S gen
    (fun g => (h.choose.full g).choose) (fun g _ => (h.choose.full g).choose_spec)

theorem chosen_length : (chooseSupply V ok S gen h).keys.length ≤ S.length :=
  steps h.choose h.choose_spec.1 h.choose_spec.2.1 V ok S gen
    (fun g => (h.choose.full g).choose) (fun g _ => (h.choose.full g).choose_spec)

theorem for_state [Fintype α] (L : List (Perm α)) (u : Sims.Base (⊤ : Subgroup (groupOf L))
    (Finset.univ.toList (α := α))) (p : Funded (groupOf L) l n c ε) :
    (chooseSupply Finset.univ.toList u (internal L) (internal_all L) p).keys.length ≤ L.length :=
  (chosen_length _ u (internal L) (internal_all L) p).trans_eq
    (by simp [Short.internal])

end QIso.KnownBoard


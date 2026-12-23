import Quasigroup.PhaseScanRelation

/-! The original key lists are exactly the generator columns of the offset action. Every primary graph can reuse these same lists. -/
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

def column (k : Fin S.length) (a : Index n B S) : ZMod n := a.val.2[k.val]?.getD 0

theorem read_column (k : Fin S.length) :
    column (n := n) (B := B) k = (action r n B).offset (S.get k) := by
  obtain ⟨v,t⟩ := r.sound (S.get k) (subset_closure (List.get_mem S k))
  rw [(translation r t).2]
  funext a
  have h := models r a
  change a.val.2[k.val]?.getD 0 = (model r n B a).L v
  rw [←h.2,encode,List.getElem?_map,List.getElem?_eq_getElem k.isLt]
  change (model r n B a).value (S.get k • a.val.1) - (model r n B a).value a.val.1 = _
  rw [t.2,(model r n B a).shift h.1.symm,add_sub_cancel_right]

variable {D : Type*} [AddCommGroup D] [DecidableEq D]

def valid (f : ZMod n →+ D) (e : Eight (Index n B S)) : Bool :=
  (List.finRange S.length).all fun k => decide (delta (fun i => f (column k i)) e = 0)

theorem valid_iff (f : ZMod n →+ D) (e : Eight (Index n B S)) :
    valid f e = true ↔ delta ((action r n B).reduce f).L e = 0 := by
  rw [relation (lower (layer r) f),valid,List.all_eq_true]
  constructor
  · intro h g m
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp m
    have v := of_decide_eq_true (h k (List.mem_finRange k))
    rw [read_column r] at v
    exact v
  · intro h k _
    rw [read_column r]
    exact decide_eq_true (h _ (List.get_mem S k))

end QIso.PhaseScan


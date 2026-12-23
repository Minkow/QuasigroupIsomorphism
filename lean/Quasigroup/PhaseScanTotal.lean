import Quasigroup.PhaseScanModel

/-! A bound on all intermediate row identifiers for an arbitrary group. For a splitting abelian layer the bound is attained exactly. -/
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

omit r in
theorem num_keys : (keys n B S).length = Nat.card (Index n B S) := by
  letI := (positions n B S).present
  rw [Nat.card_eq_fintype_card,←(positions n B S).size]
  exact List.length_attach.symm

omit r in
theorem total_le : (keys n B S).length ≤ Fintype.card X := by
  classical
  have emb (x : X) : Nonempty (↥(scan n x S) ↪ ↥(orbit S x)) := by
    letI := Fintype.ofFinite ↥(orbit S x)
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,←Nat.card_eq_fintype_card]
    exact count
  let u := fun x => (emb x).some
  let t := fun a : Index n B S =>
    (u a.val.1 ⟨a.val.2,(key_mem.mp a.property).2⟩).val
  have h (a : Index n B S) : base B S (t a) = a.val.1 :=
    (same (u a.val.1 ⟨a.val.2,(key_mem.mp a.property).2⟩).property).trans
      (key_mem.mp a.property).1
  rw [num_keys,←Nat.card_eq_fintype_card]
  apply Nat.card_le_card_of_injective t
  intro a b e
  have v := (h a).symm.trans ((congrArg (base B S) e).trans (h b))
  rcases a with ⟨⟨x,L⟩,m⟩
  rcases b with ⟨⟨y,M⟩,w⟩
  change x = y at v
  subst y
  have f : (⟨L,(key_mem.mp m).2⟩ : ↥(scan n x S)) = ⟨M,(key_mem.mp w).2⟩ :=
    (u x).injective (Subtype.ext e)
  exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val f))

theorem total_eq [Finite A] [Module (ZMod n) A] :
    (keys n B S).length = Fintype.card X := by
  rw [num_keys,Nat.card_congr (model r n B),Row.total,Nat.card_eq_fintype_card]

end QIso.PhaseScan


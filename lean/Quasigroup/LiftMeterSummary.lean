import Quasigroup.LiftMeterRows

/-! Merge once and return both the full answer and the sum of the observed digit counts. Only calls inside the backward translation procedure are charged here. -/
set_option autoImplicit false
namespace QIso.LiftMeter
open VectorChain
open Short Shifts FlagScan VectorModel Subgroup Isolation
universe u v
variable {G : Type u} [Group G] [Finite G] {J : Subgroup G}
    {L : List G × List G} {r b t : ℕ}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y} {m : ℕ}
    (sz : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U) (pos : 0 < m)
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8192
open Separation
variable {Z : KernelScan.Output G} {p : ℕ}
variable (h : Ready Z b r p) (A : Stage G)
variable (mass : Nat.card G ≤ 2^b) (pol : Adic.Policy Z.cut.J b m (footprint G m p A.board.degree))
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 1700000
open Glue Schreier
variable (s : Terminals sz base pos h A)

theorem add_rows {α : Type*} (L : List (α × ℕ)) {j : ℕ}
    (per : ∀ w ∈ L, w.2 ≤ j) : (L.map Prod.snd).sum ≤ L.length * j := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.forall_mem_cons] at per
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih per.2) per.1

noncomputable def outcome : State G × ℕ :=
  let a := rows sz base pos h A mass pol s
  (Soluble.shrink (Sims.member U m) (Records.join (a.map Prod.fst)),(a.map Prod.snd).sum)

theorem final_eq :
    (outcome sz base pos h A mass pol s).1 =
      (submit sz base pos h A (job sz base pos h A mass pol s)).val := by
  unfold outcome
  dsimp only
  rw [erase]
  rfl

theorem digits :
    (outcome sz base pos h A mass pol s).2 ≤ Z.cut.lists.1.length * Nat.log 2 (Nat.card (kernel Z b)) := by
  have u := add_rows _ (bounded sz base pos h A mass pol s)
  rw [rows,List.length_map] at u
  exact u

theorem summary :
    let a := outcome sz base pos h A mass pol s
    (reply a.1).Correct A.board.Match ∧ (∀ x T, a.1 = some (x,T) → T.length ≤ b) ∧
    a.2 ≤ r*b := by
  dsimp only
  have c := VectorChain.summary sz base pos h A (job sz base pos h A mass pol s) mass
  rw [final_eq]
  refine ⟨c.1,c.2.2.1,(digits sz base pos h A mass pol s).trans (Nat.mul_le_mul h.split.2.1 ?_)⟩
  have v : Nat.card (kernel Z b) ≤ 2^b :=
    (Nat.card_le_card_of_injective _ (kernel Z b).subtype_injective).trans
      ((Nat.card_le_card_of_injective _ Z.cut.J.subtype_injective).trans mass)
  exact (Nat.log_mono_right v).trans (Nat.log_pow (by decide : 1 < 2) b).le

end QIso.LiftMeter


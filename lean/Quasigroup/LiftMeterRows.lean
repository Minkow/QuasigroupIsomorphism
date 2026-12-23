import Quasigroup.LiftMeterBranch

/-! Store each corrected coset together with the number of calls made on that branch. Projection onto the list of cosets recovers exactly the list before the last merge. -/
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

noncomputable def row (g : G) : State G × ℕ :=
  let z := traces sz base pos h A mass pol s g
  let a := Soluble.shrink (subtest (Sims.member U m) Z.cut.J) z.answer.val
  (Records.shift g (Sims.push Z.cut.J.subtype a),z.calls)

noncomputable def rows : List (State G × ℕ) :=
  Z.cut.lists.1.map (row sz base pos h A mass pol s)

theorem erase :
    (rows sz base pos h A mass pol s).map Prod.fst =
      batch sz base pos h A (job sz base pos h A mass pol s) := by
  rw [rows,List.map_map]
  refine List.map_congr_left (fun g _ => ?_)
  change (row sz base pos h A mass pol s g).1 = _
  unfold row
  dsimp only
  rw [same]
  rfl

theorem length :
    (rows sz base pos h A mass pol s).length ≤ r := by
  rw [rows,List.length_map]
  exact h.split.2.1

theorem bounded :
    ∀ w ∈ rows sz base pos h A mass pol s, w.2 ≤ Nat.log 2 (Nat.card (kernel Z b)) := by
  intro w hw
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hw
  exact local_bound sz base pos h A mass pol s g

end QIso.LiftMeter


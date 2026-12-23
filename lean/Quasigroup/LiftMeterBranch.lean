import Quasigroup.LiftMeterChain
import Quasigroup.VectorChainFootprint

/-! Instantiate the traversal on the actual subgroup, kernel and coset representatives. The prime procedure is required only for the cut group and its subgroups. -/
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

noncomputable def plan (g : G) :
    Plan (branchAt sz base pos h A g) (Nat.log 2 (Nat.card (kernel Z b))) := by
  let bg := cutBase base Z.cut.J
  let all := all_keys h.split.2.2.1
  have room := (Nat.card_le_card_of_injective _ Z.cut.J.subtype_injective).trans mass
  exact compilePlan (legal sz bg pos Z.files.rows) h.valid (kills h.valid sz bg)
    (Sims.decides sz bg) (enough h.valid sz bg all) all (sectionSize_eq h.valid sz bg)
    pol room (atRep A Z.cut.J g) (budget sz base h A g)

abbrev Terminals := ∀ g, (branchAt sz base pos h A g).last.board.Answer

variable (s : Terminals sz base pos h A)

noncomputable def traces (g : G) := (plan sz base pos h A mass pol g).reverse (s g)

noncomputable def job (g : G) : Job sz base pos h A g :=
  ⟨(plan sz base pos h A mass pol g).solver,s g⟩

theorem same (g : G) :
    (traces sz base pos h A mass pol s g).answer =
      resolve sz base pos h A (job sz base pos h A mass pol s) g :=
  (plan sz base pos h A mass pol g).same _

theorem local_bound (g : G) :
    (traces sz base pos h A mass pol s g).calls ≤ Nat.log 2 (Nat.card (kernel Z b)) :=
  (plan sz base pos h A mass pol g).budget _

theorem halt (g : G) (e : (s g).val = none) :
    (traces sz base pos h A mass pol s g).answer.val = none ∧
    (traces sz base pos h A mass pol s g).calls = 0 :=
  (plan sz base pos h A mass pol g).reject _ e

end QIso.LiftMeter


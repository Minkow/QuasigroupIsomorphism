import Quasigroup.PositionScanBranch

/-! One traversal of the representative list, followed by the final merge. The count includes left recursion, right requests, flag nodes, matrix calls and reverse digit calls. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open TerminalScan Shifts Short VectorModel Separation FlagScan VectorChain
open Carry Wiring ExplicitPosition
universe u v
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 195000
set_option maxHeartbeats 1200000
variable {C R : Type u} [Group C] [Group R] {I : Type u} {X : I → Axis.{u}}
    {a h d : ℕ}

variable {G : Type u} [Group G] [Finite G] {Z : KernelScan.Output G} {n r b p m : ℕ}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y}
    (sz : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U) (pos : 0 < m)
    (A : Access Z b r p n) (T : Stage G)
    (q : Charts Z.cut.data.view.range h d a) (small : footprint G m p T.board.degree ≤ h)
variable (s : Tasks sz base pos A T q small) (mass : Nat.card G ≤ 2^b)
    (pol : Adic.Policy Z.cut.J b m (footprint G m p T.board.degree))

open Schreier Glue

def runAll :=
  let rows := Z.cut.lists.1.map (branch sz base pos A T q small s mass pol)
  (Soluble.shrink (Sims.member U m) (Records.join (rows.map Prod.fst)),(rows.map Prod.snd).sum)

theorem forget :
    (runAll sz base pos A T q small s mass pol).1 =
      (outcome sz base pos A T q small s mass pol).1 := by
  have e : (Z.cut.lists.1.map (branch sz base pos A T q small s mass pol)).map Prod.fst =
      (LiftMeter.rows sz base pos A.toReady T mass pol
        (terminals sz base pos A T q small s)).map Prod.fst := by
    rw [List.map_map,LiftMeter.rows,List.map_map]
    apply List.map_congr_left
    intro g _
    have h := congrArg Prod.fst (row sz base pos A T q small s mass pol g)
    exact h
  unfold runAll
  dsimp only
  rw [e]
  rfl

variable {c : ℕ} (size : Factors.PrimitiveSize.{u}) (law : PrimeCuts.PrimitiveInput.{u} c)
include size law
theorem bill :
    (runAll sz base pos A T q small s mass pol).2 ≤ Z.cut.lists.1.length *
      (tariff d c h + Nat.log 2 (Nat.card (VectorChain.kernel Z b))) := by
  simp only [runAll,List.map_map]
  exact Soluble.sum_list _ _ _ (branch_cost sz base pos A T q small s mass pol size law)

theorem summary :
    let o := runAll sz base pos A T q small s mass pol
    (reply o.1).Correct T.board.Match ∧ (∀ g L, o.1 = some (g,L) → L.length ≤ b) ∧
    o.2 ≤ r*(tariff d c h+b) := by
  have e := identity sz base pos A T q small s mass pol
  dsimp only
  rw [forget]
  refine ⟨e.1,e.2.1,(bill sz base pos A T q small s mass pol size law).trans
    (Nat.mul_le_mul A.split.2.1 (Nat.add_le_add_left ?_ _))⟩
  have u : Nat.card (VectorChain.kernel Z b) ≤ 2^b :=
    (Nat.card_le_card_of_injective _ (VectorChain.kernel Z b).subtype_injective).trans
      ((Nat.card_le_card_of_injective _ Z.cut.J.subtype_injective).trans mass)
  exact (Nat.log_mono_right u).trans_eq (Nat.log_pow (by decide : 1 < 2) _)

end QIso.PositionScan


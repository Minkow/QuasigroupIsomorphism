import Quasigroup.CappedOrbit
import Quasigroup.SiftMemo

/-! A point stabilizer calculation needs only an orbit bound for the marked point. The ambient action can be much larger and need not be faithful. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {T S : List G} {U : List X} {b : ℕ}

def advance (member : G → List G → Bool) (b : ℕ) (S : List G) (x : X) : ℕ × List G :=
  let T := Records.capped S b x
  (T.length,select member (raw (Position.fixes x) S T))

variable [Finite G] {x : X} (room : Nat.card (MulAction.orbit G x) ≤ b)
include room

omit [DecidableEq X] in
theorem piece (S : List G) : Small (groupOf S) (stabilizes x) b := by
  haveI : Finite (MulAction.orbit G x) := Set.finite_range _
  let i : G → MulAction.orbit G x := fun g => ⟨g • x,g,rfl⟩
  refine by_values i room ?_
  intro g _ h _ e
  have eq : g • x = h • x := congrArg Subtype.val e
  change (h⁻¹*g) • x = x
  rw [mul_smul,eq,inv_smul_smul]

omit [DecidableEq X] in
theorem room_restrict (S : List G) : Nat.card (MulAction.orbit (groupOf S) x) ≤ b := by
  haveI : Finite (MulAction.orbit G x) := Set.finite_range _
  have a : MulAction.orbit (groupOf S) x ⊆ MulAction.orbit G x := by
    rintro y ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  exact (Nat.card_le_card_of_injective _ (Set.inclusion_injective a)).trans room

theorem reached_all (S : List G) :
    (Records.capped S b x).length = Nat.card (MulAction.orbit (groupOf S) x) := by
  have eq : (↑(Records.points S b x).toFinset : Set X) = MulAction.orbit (groupOf S) x := by
    ext y
    exact List.mem_toFinset.trans ⟨Records.reached S b x,Records.all_reached S b x
      (Bool.eq_false_iff.mpr (mt (Records.large_iff S b x).mp (not_lt.mpr (room_restrict room S))))⟩
  have e := congrArg Set.ncard eq
  rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup (Records.distinct S b x),
    Records.points,List.length_map] at e
  exact e

variable {member : G → List G → Bool} (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)
include ok

theorem step (S : List G) :
    groupOf (advance member b S x).2 = groupOf S ⊓ stabilizes x := by
  rw [advance,Short.generates ok]
  exact intersection_result (Position.fixes_ok x) (piece room S)

theorem factor (S : List G) :
    Nat.card (groupOf (advance member b S x).2) * (advance member b S x).1 =
      Nat.card (groupOf S) := by
  rw [step room ok,inf_comm]
  change _ * (Records.capped S b x).length = _
  rw [reached_all room S]
  exact Records.orbit_order (1:G) S x

end QIso.SmallMove


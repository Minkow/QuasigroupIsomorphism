import Quasigroup.FibreActionBound
import Quasigroup.FibreSizeOutput

/-! A common order bound holds on every path. The unit call is the only ready call that can return its input list unchanged. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLedger
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
variable (t : Input C X n k)
open FibreAction FibreDrive
variable {M d : ℕ}
structure Room (C : Call V a b O) (n d : ℕ) : Prop where
  ground : Fintype.card α ≤ n
  base : Nat.card C.G ≤ 2^d
  lift : Nat.card C.H ≤ 2^d

namespace Room
variable (u : Room C n d)
include u

theorem log : Nat.log2 (Nat.card C.G) ≤ d := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_mono_right u.base).trans_eq (Nat.log_pow (by decide) _)

theorem axis : Nat.card V.Names * n^k ≤ n*n^k :=
  Nat.mul_le_mul_right _ (V.index_count.trans u.ground)

theorem first (p : C.BasePass) : Room p.next n d :=
  ⟨u.ground,u.base,(Nat.card_le_card_of_injective _ p.s.W.subtype_injective).trans u.lift⟩

theorem unary (p : C.UnaryPass) : Room p.next n d :=
  ⟨u.ground,u.base,(Nat.card_le_card_of_injective _ p.s.W.subtype_injective).trans u.lift⟩

theorem top (s : C.Split) : Room s.top n d :=
  ⟨u.ground,u.base,(FibreDrive.order s).trans u.lift⟩

theorem bottom (s : C.Split) (r : C.H) (h : s.top.ok (s.q r)) : Room (s.bottom r h) n d :=
  ⟨u.ground,(Nat.card_le_card_of_injective _ (s.L.result C.B).subtype_injective).trans
    (u.top s).lift,(Nat.card_le_card_of_injective _ (s.L.preimage C.B).subtype_injective).trans
    u.lift⟩

theorem restore {i : Mode} (z : Result C i) :
    FibreLift.width (FibrePass.restore t z) ≤ d + n*n^k :=
  (FibrePass.short t z u.ground).trans (Nat.add_le_add_right u.log _)
end Room
end QIso.FibreLedger


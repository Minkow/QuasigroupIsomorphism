import Quasigroup.FibreSlotChart
import Quasigroup.FibreTrailSize
import Quasigroup.FibreLinearData

/-! The selected prime has a nonzero coordinate. Bound the graph action, its field and all coordinate orders using the actual call data. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreSlot
open Glue Glue.Active Glue.Family Equiv FibreArchive
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 18500

open Gluing RowCost
variable {X : Type u} (t : FibrePass.Input C X n k) {p z : ℕ} [Fact p.Prime] (c : Chart p C.K)

omit [Fact p.Prime] in
theorem nonempty (ne : prime C.K ≠ 0) : Nontrivial (Space c.E) := by
  obtain ⟨i,e⟩ := (selected_prime ne).2
  letI : Nontrivial (lower C.K i) := (layer C.K i).nontrivial_iff_ne_bot.mpr e
  letI : Nontrivial (C.K i) := (layer C.K i).subtype_injective.nontrivial
  letI : Nontrivial (c.E i) := (c.e i).symm.injective.nontrivial
  exact (Pi.single_injective (M := c.E) i).nontrivial

include t in
omit [Fact p.Prime] in
theorem cap (i : V.Names) : Nat.card (c.E i) ≤ n^k := (c.order i).trans_le (t.cap i)

include t c in
theorem field (ne : prime C.K ≠ 0) : p ≤ n^k := by
  letI := nonempty c ne
  obtain ⟨x,hx⟩ := exists_ne (0 : Space c.E)
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have a := Nat.card_le_card_of_injective _ (smul_left_injective (ZMod p) hi)
  rw [Nat.card_eq_fintype_card (α := ZMod p),ZMod.card] at a
  exact a.trans (cap t c i)

variable {F : Call V 3 b O} (s : FibrePass.Input F X n k) (f : Chart p F.K)

include s in
theorem window (ne : prime F.K ≠ 0) (size : Fintype.card α ≤ n)
    (big : 2 ≤ n) (hz : 1 ≤ z) (small : k ≤ z^6) (U : Finset V.Names) :
    Nat.card (Laws.Window (f.equations F.A) U (limit z)) ≤ n^(481*z^8) :=
  FibreTrail.positions _ size big hz small (cap s f) (field s f ne) U

end QIso.FibreSlot


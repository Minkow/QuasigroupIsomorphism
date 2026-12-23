import Quasigroup.FibreLinkSupply
import Quasigroup.FibreLinkScale

/-! For every possible call, project to the original base and charge the kernel by the maintained factor budget. This order estimate is independent of the number of previous splits. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
open Glue.Family FibrePass
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
open Clifford KnownBoard PrimeCuts
variable {c m : ℕ} {ε : ℝ} [Finite O] (w : NameBoard.Ready n c ε)
    (big : Fintype.card α ≤ n) (room : m ≤ costLog n)
    (order : Nat.card O ≤ 2^(6*costLog n*costLog n))

variable (C : Call V 3 (fun _ => (k : ℝ)*m) O)
include w big room
omit [Finite O] in
theorem kernel : Nat.card C.σ.ker ≤ 2^(k*costLog n*costLog n) := by
  have cap : ∀ _ : V.Names, (k : ℝ)*m ≤ (k : ℝ)*costLog n :=
    fun _ => by gcongr
  have h := (C.costs cap (big.trans (binary w.core.big)) (by positivity)).1
  apply of_log Nat.card_pos
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,←sq]
  exact h

include order
theorem full : Nat.card C.G ≤ 2^((6+k)*costLog n*costLog n) := by
  rw [C.σ.ker.card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange C.σ).toEquiv,
    Nat.add_mul,Nat.add_mul,pow_add]
  exact Nat.mul_le_mul ((Nat.card_le_card_of_injective _
    C.σ.range.subtype_injective).trans order) (kernel w big room C)

omit w big room order in
def uniform (w : NameBoard.Ready n c ε) (big : Fintype.card α ≤ n) (room : m ≤ costLog n)
    (order : Nat.card O ≤ 2^(6*costLog n*costLog n)) :
    Space V 3 (fun _ => (k : ℝ)*m) O where
  l := profile w k
  cap D i := ⟨full w big room order D, positions w big V i, positions w big V i⟩

end QIso.FibreLink


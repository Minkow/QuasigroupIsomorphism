import Quasigroup.MillerCorrect

/-! Use the closure of the currently assigned points in the proof only. A forced placement preserves the available depth. At a fresh guess the closure doubles, with a separate unit for the first choice. -/
set_option autoImplicit false
namespace QIso.Miller
open Finset Equiv Short Schreier Glue Soluble
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α] {P Q : Table α}
  {x y z : α} {f : Perm α} {n k b : ℕ}
namespace Reserve
variable (P : Table α) (S : Finset α)

noncomputable def weight := max 1 (2*(P.generated S).card)

def Enough (b : ℕ) := max 1 (2*Fintype.card α) < 2^(b+1)*weight P S

omit [DecidableEq α] in
theorem low : 1 ≤ weight P S := le_max_left _ _

omit [DecidableEq α] in
theorem high : weight P S ≤ max 1 (2*Fintype.card α) :=
  max_le_max le_rfl (Nat.mul_le_mul_left _ (card_le_univ _))

omit [DecidableEq α] in
theorem initial : Enough P S ((Fintype.card α).log2+1) := by
  have t := Nat.lt_log2_self (n := Fintype.card α)
  have h : max 1 (2*Fintype.card α) < 2^((Fintype.card α).log2+1+1) := by
    rw [pow_succ' _ ((Fintype.card α).log2+1)]
    omega
  exact h.trans_le (Nat.le_mul_of_pos_right _ (low P S))

theorem monotone (x : α) : weight P S ≤ weight P (insert x S) := by
  refine max_le_max le_rfl (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro y i
  rw [Table.in_generated] at i ⊢
  exact P.gen_mono (coe_subset.mpr (subset_insert x S)) i

theorem twice (closed : P.Closed ↑S) (hi : x ∉ S) :
    2*weight P S ≤ weight P (insert x S) := by
  have eq : P.generated S = S := by
    ext i
    rw [Table.in_generated]
    exact ⟨fun h => P.gen_le closed Set.Subset.rfl h,fun h => P.seed _ h⟩
  have e : x ∈ P.generated (insert x S) :=
    (P.in_generated _ _).mpr (P.seed _ (mem_insert_self _ _))
  have grow := P.doubling S _ closed (P.generated_closed _) (fun y i =>
    (P.in_generated _ _).mpr (P.seed _ (mem_insert_of_mem i))) e hi
  have pos := card_pos.mpr (show (P.generated (insert x S)).Nonempty from ⟨x,e⟩)
  unfold weight
  rw [eq]
  omega

theorem keep (u : Enough P S b) (x : α) : Enough P (insert x S) b :=
  lt_of_lt_of_le u (Nat.mul_le_mul_left _ (monotone P S x))

theorem spend (u : Enough P S b) (closed : P.Closed ↑S) (hi : x ∉ S) :
    ∃ j, b = j+1 ∧ Enough P (insert x S) j := by
  have m := twice P S closed hi
  cases b with
  | zero =>
    have e := m.trans (high _ _)
    exact False.elim ((not_lt_of_ge e) u)
  | succ j =>
    refine ⟨j,rfl,lt_of_lt_of_le u ?_⟩
    rw [pow_succ _ (j+1),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ m

end Reserve

end QIso.Miller


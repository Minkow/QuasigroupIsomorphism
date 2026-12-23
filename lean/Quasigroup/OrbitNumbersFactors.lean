import Quasigroup.OrbitNumbersOrbit

/-! Read the factors of the order from one completed table. Each factor is a positive integer at most the size of the original permutation domain. -/
set_option autoImplicit false
namespace QIso.OrbitNumbers
open Short Sims Schreier
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {H : Subgroup G} {S T : List G} {U : List X} {x : X} {b : ℕ}
set_option maxHeartbeats 550000

def factors : List X → List G → List ℕ
  | [],_ => []
  | x::U,T => (images x ((1:G)::T)).card :: factors U (below x T)

theorem count (U : List X) (T : List G) : (factors U T).length = U.length := by
  induction U generalizing T with
  | nil => rfl
  | cons x U ih => rw [factors,List.length_cons,List.length_cons,ih]

theorem sizes [Finite X] (U : List X) (T : List G) :
    ∀ a ∈ factors U T, 0 < a ∧ a ≤ Nat.card X := by
  induction U generalizing T with
  | nil => simp [factors]
  | cons x U ih =>
    rw [factors,List.forall_mem_cons]
    refine ⟨⟨Finset.card_pos.mpr ⟨x,?_⟩,?_⟩,ih _⟩
    · simp [images]
    letI := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _

theorem product (base : Base H U) (le : groupOf T ≤ H) (cl : Closed U T) :
    (factors U T).prod = Nat.card ↥(groupOf T) := by
  induction U generalizing H T with
  | nil =>
    have h : groupOf T = ⊥ := bot_unique fun g m =>
      Subgroup.mem_bot.mpr (base g (le m) (by simp))
    rw [factors,List.prod_nil,h,Subgroup.card_bot]
  | cons x U ih =>
    rw [factors,List.prod_cons,ih base.drop (below_group le) cl.drop]
    exact factored base le cl

def read (U : List X) (b : ℕ) (S : List G) := factors U (table U b S)

theorem order [Finite X] (size : Nat.card X ≤ b) (base : Base (⊤ : Subgroup G) U) (S : List G) :
    (read U b S).prod = Nat.card ↥(groupOf S) := by
  obtain ⟨e,h⟩ := built size base S
  rw [read,product base le_top h,e]

end QIso.OrbitNumbers


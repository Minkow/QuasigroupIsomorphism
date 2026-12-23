import Quasigroup.OrbitNumbersFactors

/-! Factor only orbit lengths. No trial division of the order of the whole group is necessary, even if that order is much larger than the permutation domain. -/
set_option autoImplicit false
namespace QIso.OrbitNumbers
open Short Sims Schreier
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {H : Subgroup G} {S T : List G} {U : List X} {x : X} {b : ℕ}
set_option maxHeartbeats 550000

def collect : List ℕ → Finset ℕ
  | [] => ∅
  | a::L => a.primeFactors ∪ collect L

theorem collect_eq {L : List ℕ} (nz : ∀ a ∈ L, 0 < a) :
    collect L = L.prod.primeFactors := by
  induction L with
  | nil => simp [collect]
  | cons a L ih =>
    rw [List.forall_mem_cons] at nz
    have n : L.prod ≠ 0 := List.prod_ne_zero (fun h => (nz.2 0 h).ne' rfl)
    rw [collect,List.prod_cons,ih nz.2,Nat.primeFactors_mul nz.1.ne' n]

def support (U : List X) (b : ℕ) (S : List G) := collect (read U b S)

theorem exact [Finite X] (size : Nat.card X ≤ b) (base : Base (⊤ : Subgroup G) U)
    (gen : groupOf S = H) : support U b S = (Nat.card H).primeFactors := by
  rw [support,collect_eq (L := read U b S) (fun a m => (sizes U (table U b S) a m).1),order size base,gen]

theorem cap [Finite X] (size : Nat.card X ≤ b) (base : Base (⊤ : Subgroup G) U)
    (S : List G) (pos : 0 < b) : Separation.Cap (support U b S) b := by
  rw [exact size base (rfl : groupOf S = _)]
  exact ⟨fun _ h => (Nat.mem_primeFactors.mp h).1,pos⟩

theorem below_group [Finite G] [Finite X] (size : Nat.card X ≤ b)
    (base : Base (⊤ : Subgroup G) U) (S : List G) :
    support U b S ⊆ (Nat.card G).primeFactors := by
  rw [exact size base (rfl : groupOf S = _)]
  exact Nat.primeFactors_mono (groupOf S).card_subgroup_dvd_card Nat.card_pos.ne'

end QIso.OrbitNumbers


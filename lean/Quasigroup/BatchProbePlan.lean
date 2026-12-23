import Quasigroup.BatchProbeCover

/-! Compile a call into disjunctions of initial row tests. The length of a disjunction times the remaining row volume must stay below the original allowance for that row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchProbe
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 15200
variable {X : Type u} {M : ℕ}

structure Plan (C : Call V a b O) (X : Type u) (M : ℕ) where
  check : X → V.Strip a → Bool
  keys : C.H → V.Strip a → List X
  valid : ∀ g j, C.B.ok g j ↔ ∃ x ∈ keys g j, check x j = true
  limit : ∀ g j, (keys g j).length * Nat.card (Row C j) ≤ M

variable (p : Plan C X M)

def test : BatchSlice.Test C.B where
  run g j := (p.keys g j).any (fun x => p.check x j)
  ok g j := List.any_eq_true.trans (p.valid g j).symm

def start (q : BatchSlice.Test C.B) (h : BatchSlice.Cap C n k)
    (big : 2 ≤ n) : Plan C C.H (n^(k*a)) where
  check := q.run
  keys g _ := [g]
  valid g j := by simp [q.ok]
  limit g j := by
    rw [List.length_singleton,one_mul,Row,Tuple,Nat.card_pi,pow_mul]
    have e := prod_le_prod' (s := univ) (fun i _ => h (i : ↥j.val).val)
    rw [prod_const,card_univ,Fintype.card_coe] at e
    exact e.trans (Nat.pow_le_pow_right (pow_pos (by omega : 0 < n) k) j.property.2)

theorem sum_bound {Y : Type*} (L : List Y) (f : Y → List X) (u : ℕ)
    (h : ∀ y, (f y).length * u ≤ M) : (L.flatMap f).length * u ≤ L.length*M := by
  induction L with
  | nil => simp
  | cons y L ih =>
    rw [List.flatMap_cons,List.length_append,Nat.add_mul,List.length_cons,
      Nat.succ_mul,Nat.add_comm _ M]
    exact Nat.add_le_add (h y) ih

end QIso.BatchProbe


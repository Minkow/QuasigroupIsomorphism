import Quasigroup.AffineSeries

/-! Record the inner cost of each subgroup call in its actual order. The outer counter still charges one unit for a failed call. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c : ℕ}
set_option maxHeartbeats 1400000

abbrev Output {H : Type u} [Group H] [Finite H] (q : H → Prop) :=
  {s : State H // (reply s).Correct q ∧ compressed s}

abbrev Task (G : Type u) [Group G] [Finite G] (V : Type v)
    [AddCommGroup V] [DistribMulAction G V] (b : ℕ) :=
  ∀ (S : List G) (P : Patch (groupOf S) V) (w : V),
    Output (fun g => P.error g = w) × Fin (b+1)

def erase (x : Task G M b) : Solver G M := fun S P w => (x S P w).1

structure Record (A : G → Prop) (n b : ℕ) where
  result : Result A n
  charges : List ℕ
  length : charges.length = result.calls
  each : ∀ c ∈ charges, c ≤ b

namespace Record
variable (r : Record A n b)

theorem total : r.charges.sum ≤ r.result.calls * b := by
  rw [←r.length]
  have step (L : List ℕ) (h : ∀ i ∈ L, i ≤ b) : L.sum ≤ L.length * b := by
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (L.length*b)]
      exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun _ m => h _ (List.mem_cons_of_mem _ m))
  exact step _ r.each

def change (eq : ∀ g, B g ↔ A g) : Record B n b :=
  ⟨r.result.change eq,r.charges,r.length,r.each⟩

def start (d : Result A 0) (b : ℕ) : Record A 0 b :=
  ⟨d,[],(Nat.eq_zero_of_le_zero d.upper).symm,by simp⟩

end Record

end QIso.CallCost


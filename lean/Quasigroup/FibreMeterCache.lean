import Quasigroup.FibreMeterRates

/-! Evaluate an entry only once in the initial table. The two subsequent maps project the stored answer and the charge separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeter
open Short Schreier Glue Records FibreLink
universe u
variable {G I J : Type u} [Group G]
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 370000
variable [Finite I] [Finite J] {r : Rate} {l : Limits}
    {R : FibreLink.Matrix G I J} (T : Item G I J r) (S : List G)

structure Cache (T : Item G I J r) (S : List G) where
  raw : List (Matrix.Cell G I J)
  bills : List r.Amount
  eq : raw = Matrix.store (erase T) S
  count : bills.length = Nat.card I * Nat.card J

@[noinline] def cache : Cache T S := by
  let a := (Matrix.pairs I J).map (fun i => (i,T 1 S i.1 i.2))
  exact ⟨a.map (fun v => (v.1,v.2.state)),a.map (fun v => v.2.amount),
    by simp only [a,List.map_map,Matrix.store,erase,Function.comp_def],
    by rw [List.length_map,show a.length = (Matrix.pairs I J).length from List.length_map _,
        ←Matrix.count (erase T) S,Matrix.store,List.length_map]⟩

variable (A : Cache T S)
def Cache.cost {T : Item G I J r} {S : List G} (B : Cache T S) :=
  B.bills.length + (B.bills.map Subtype.val).sum

omit [Group G] [Finite I] [Finite J] in
theorem sum (L : List r.Amount) : ((L.map Subtype.val).sum:ℝ) ≤ L.length*r.fee := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_ * _)]
    exact add_le_add x.property ih

theorem initial :
    (A.cost:ℝ) ≤ ((Nat.card I * Nat.card J:ℕ):ℝ)*(1+r.fee) := by
  rw [Cache.cost,Nat.cast_add,←A.count,mul_add,mul_one]
  exact add_le_add le_rfl (sum (r := r) A.bills)

end QIso.FibreMeter


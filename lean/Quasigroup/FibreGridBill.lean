import Quasigroup.FibreGridUnion

/-! Tabulate the answers and costs together. Each mark contributes a single intersection, whether or not its owner passes the target-position test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreGrid
open Short Schreier Glue Equiv Consistency Records Sweep FibreLink FibreMeter
universe u
variable {G I X : Type u} [Group G] {b : ℝ}
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 370000

open FibreMeet

theorem sum {Y : Type u} (L : List Y) (f : Y → ℕ) (h : ∀ y, (f y:ℝ) ≤ b) :
    ((L.map f).sum:ℝ) ≤ L.length*b := by
  induction L with
  | nil => simp
  | cons y L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm (_ * _)]
    exact add_le_add (h y) ih

variable [Finite X] (own : X → I) (j : I) (f : X → Result G b)

@[noinline] def values := (BatchSlice.list X).map fun x => (x,f x)

def batch : Result G (Nat.card X*b) where
  state := Records.join ((values f).map fun p =>
    if own p.1 = j then p.2.state else none)
  spent := ((values f).map (fun p => p.2.spent)).sum
  paid := by
    have e : (values f).length = Nat.card X := by
      rw [values,List.length_map,BatchSlice.size]
    rw [←e]
    exact sum _ _ (fun p => p.2.paid)

theorem batch_eq : (batch own j f).state = collect own j (fun x => (f x).state) := by
  simp only [batch,values,collect,List.map_map,Function.comp_def]

variable (q : Solver G b)

def two (t : Result G (Nat.card X*b)) (a s : State G) : Result G ((Nat.card X+2:ℕ)*b) :=
  let u := q.run a t.state
  let v := q.run s u.state
  ⟨v.state,t.spent+u.spent+v.spent,by
    push_cast
    linarith [t.paid,u.paid,v.paid]⟩

end QIso.FibreGrid


import Quasigroup.CachePacked
import Quasigroup.MillerTable

/-! Use cached sifting inside every branch of the executable generator search. The stored permutations, generator order, leaf and node counts all agree with the original recursion. -/
set_option autoImplicit false
namespace QIso.Miller
open Finset Equiv Short Schreier Glue Soluble
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α] {P Q : Table α}
  {x y z : α} {f : Perm α} {n k b : ℕ}
namespace Buffered
variable (P Q : Table (Fin n)) (s : Partial (Fin n)) (recall : Partial (Fin n) → Report (Fin n))
open Order

def reduce (l : List (Report (Fin n))) : Report (Fin n) :=
  let t := Soluble.gather l
  ⟨Sims.Cache.finish (Equiv.refl _) t.state,t.nodes,t.leaves⟩

def act : Instruction P s.keys → Report (Fin n)
  | .done _ => s.leaf P Q
  | .product i j _ _ h =>
      countOne (offer recall s h (Q.mul (s.imageAt i) (s.imageAt j)))
  | .root _ h _ => reduce ((List.finRange n).map (offer recall s h))

def step : Report (Fin n) :=
  if s.consistent P Q then act P Q s recall ((standard n).next P s.keys)
  else rejected _

def search : ℕ → Partial (Fin n) → Report (Fin n)
  | 0 => fun t => t.leaf P Q
  | k+1 => fun t => step P Q t (search k)

def solve := search P Q n (Partial.empty _)

theorem reduce_eq (l : List (Report (Fin n))) : reduce l = (standard n).gather l := by
  rw [reduce,Order.gather]
  simp only [Sims.Cache.finish_eq (Equiv.refl _) (standard n).full]

theorem act_eq (i : Instruction P s.keys) :
    act P Q s recall i = (standard n).applyStep P Q recall s i := by
  cases i with
  | root => exact reduce_eq _
  | done | product => rfl

theorem step_eq : step P Q s recall = (standard n).step P Q recall s := by
  rw [step,Order.step,act_eq]
  split <;> rfl

theorem search_eq (k : ℕ) : search P Q k = (standard n).search P Q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext t
    simp only [search,Order.search,step_eq,ih]

theorem solve_eq : solve P Q = Miller.solve P Q := by
  rw [solve,Miller.solve,Order.solve,Fintype.card_fin,search_eq]

end Buffered

end QIso.Miller


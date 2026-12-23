import Quasigroup.MillerFinal

/-! Executable depth-first recursion on a short generating sequence. Test old products before continuing. Every free choice is followed by an immediate merge and group membership compression. -/
set_option autoImplicit false
namespace QIso.Miller
open Finset Equiv Short Schreier Glue Soluble
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α] {P Q : Table α}
  {x y z : α} {f : Perm α} {n k b : ℕ}
namespace Order
variable (d : Order α) (P Q : Table α) (nextStep : Partial α → Report α)
  (s : Partial α)

def offer (hx : x ∉ s.keys) (y : α) : Report α :=
  if h : y ∉ s.used then nextStep (s.put hx h) else rejected α

def countOne (v : Report α) : Report α := ⟨v.state,v.nodes+1,v.leaves⟩

def gather (l : List (Report α)) : Report α :=
  let v := Soluble.gather l
  ⟨shrink (Sims.member d.list d.list.length) v.state,v.nodes,v.leaves⟩

def applyStep : Instruction P s.keys → Report α
  | .done _ => s.leaf P Q
  | .product i j _ _ h =>
      countOne (offer nextStep s h (Q.mul (s.imageAt i) (s.imageAt j)))
  | .root _ h _ => d.gather (d.list.map (offer nextStep s h))

def step : Report α :=
  if s.consistent P Q then d.applyStep P Q nextStep s (d.next P s.keys)
  else rejected α

def search : ℕ → Partial α → Report α
  | 0 => fun t => t.leaf P Q
  | k+1 => step d P Q (search k)

def solve : Report α :=
  d.search P Q (Fintype.card α) (Partial.empty α)

end Order

end QIso.Miller


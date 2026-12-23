import Quasigroup.RefuteRead

/-! A deterministic producer using the source rule selector. It emits nothing at a collision known to the reader. A positive branch emits a failed clash and therefore cannot give a valid refutation. -/
set_option autoImplicit false
namespace QIso.Refute
open Miller Equiv Finset
universe u v
variable {α : Type u} {n k b : ℕ}
variable [DecidableEq α] {x y : α} {f : Perm α}
  (d : Miller.Order α) (P Q : Table α) (s : Partial α)
variable (emitSub : Partial α → Code α)

def child (fresh : x ∉ s.keys) (y : α) : Code α :=
  if h : y ∉ s.used then emitSub (s.put fresh h) else []

def tell : Instruction P s.keys → Code α
  | .done _ => [.clash]
  | .product i j _ _ h =>
    .force i j :: child s emitSub h (Q.mul (s.imageAt i) (s.imageAt j))
  | .root i h _ => .split i :: d.list.flatMap (child s emitSub h)

def writeStep : Code α :=
  if s.consistent P Q then tell d P Q s emitSub (d.next P s.keys) else [.clash]

def write : ℕ → Partial α → Code α
  | 0,_ => [.clash]
  | k+1,t => writeStep d P Q t (write k)

def stream (l : ℕ) := write d P Q l (Partial.empty α)

def Impossible := ¬∃ g, s.allows P Q g

omit [DecidableEq α] in
theorem empty : Impossible P Q (Partial.empty α) ↔ ¬∃ g, P.Iso Q g := by
  apply not_congr
  exact exists_congr fun f =>
    ⟨fun t => t.1,fun v => ⟨v,fun _ i => (notMem_empty _ i).elim⟩⟩

end QIso.Refute


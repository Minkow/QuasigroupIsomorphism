import Quasigroup.SmallMoveByClass
import Quasigroup.SmallMovePrimitive

/-! Generator construction for the exact residual on a primitive block. The sum of all conjugacy class lengths is at most the number of arrays. The proof is conditional on the one-slot primitive representation law. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallMove
open Submodule Module Clifford
universe u v w t
open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p} {N : Subgroup Q.Marginal}
  {m l c d : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open Short
variable [DecidableEq Q.X] [DecidableEq Q.Marginal]
    (e : Module.Basis (Fin Q.a) (ZMod p) Q.X) (S : List Q.Marginal)
    (gen : groupOf S = ⊤)

def isolate {G : Type u} [Group G] [DecidableEq G] {X : Type v}
    [AddCommGroup X] [DistribMulAction G X] [DecidableEq X] {a : ℕ}
    (p l : ℕ) (u : Fin a → X) (S : List G) :=
  byClass (List.ofFn u) (p^a) S
    (fun _ => pool (space p u) p (width a l) u S) (p^(l^2/2)) (p^(l^2))

include gen in
theorem local_cut (law : PrimitiveLaw.{u,v,w} p c) (pos : 0 < Q.a)
    (i : Q.Irreducible) (a : Primitive Q)
    (cost : needed c Q.a ≤ l^2/2) (floor : 8*Q.a ≤ l^2/2) :
    let u := fun j => e j
    let s := width Q.a l
    let W := pool (space p u) p s u S
    let L := isolate p l u S
    groupOf L = retained Q (p^(l^2)) ∧ 2^L.length ≤ Nat.card Q.Marginal ∧
    (classes S W.length W).flatten.length ≤ W.length ∧
    W.length ≤ (deck (space p u) p s u S).length ∧
    (deck (space p u) p s u S).length = p^(2*Q.a*s) := by
  let u := fun j => e j
  let s := width Q.a l
  let W := pool (space p u) p s u S
  have closed : stable W := stable_pool u (space_covers e) (basis_ok e) gen s
  have out := by_class gen closed (degree e) (basis_ok e)
    (lazyW := fun _ => W) rfl (access e S gen law pos i a cost floor)
  have count := deck_length (space_length p u) s u S
  exact ⟨out.1,out.2,total_length gen closed,
    (pool_length (space_length p u) s u S).trans_eq count.symm,count⟩

end QIso.SmallMove


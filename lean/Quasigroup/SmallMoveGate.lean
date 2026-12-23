import Quasigroup.SmallMoveJoint

/-! Membership by a permutation test and a list of retained local tables. The list may repeat labels. Its entries do not depend on the queried group element. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
  Short Cut
universe u v w t
variable {W : Type v} [Group W] {I : Type t} {p d l c : ℕ} [Fact p.Prime]
    (F : Family.{u,v,t} W I p)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

def wrap {P : Type w} [Group P] [DecidableEq P] (π : W →* P)
    (tests : List (π.ker → Bool)) (x : W) : Bool :=
  if h : π x = 1 then tests.all (fun t => t ⟨x,h⟩) else false

theorem wrap_ok {P : Type w} [Group P] [DecidableEq P] (π : W →* P)
    (tests : List (π.ker → Bool)) (x : W) :
    wrap π tests x = true ↔ ∃ h : x ∈ π.ker, ∀ t ∈ tests, t ⟨x,h⟩ = true := by
  rw [wrap]
  split
  · rename_i h
    rw [List.all_eq_true]
    exact ⟨fun s => ⟨h,s⟩,fun ⟨_,s⟩ => s⟩
  · rename_i h
    exact iff_of_false Bool.false_ne_true (fun ⟨k,_⟩ => h k)

def locker {G : Type u} [Group G] [DecidableEq G] {X : Type v}
    [AddCommGroup X] [DistribMulAction G X] [DecidableEq X] {a : ℕ}
    (p l : ℕ) (u : Fin a → X) (S : List G) (ρ : W →* G) : W → Bool :=
  let E := Sims.prepare (List.ofFn u) (p^a) (isolate p l u S)
  fun w => E.test (ρ w)

variable [DecidableEq (Equiv.Perm I)] [∀ i, DecidableEq (F.Q i).X]
    [∀ i, DecidableEq (F.Q i).Marginal]
    (order : List I) (dim : I → ℕ) (vec : ∀ i, Fin (dim i) → (F.Q i).X)
    (S : ∀ i, List (F.Q i).Marginal)

def gate (l : ℕ) : W → Bool :=
  wrap F.act (order.map fun i =>
    locker p l (vec i) (S i) ((F.action i).comp (inclusion (F.inside i))))

end QIso.SmallMove


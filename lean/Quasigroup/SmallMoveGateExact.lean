import Quasigroup.SmallMoveGate

/-! Correctness of testing the common block kernel followed by the primitive tests, without assuming surjectivity on any restriction to that kernel. -/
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

variable [DecidableEq (Equiv.Perm I)] [∀ i, DecidableEq (F.Q i).X]
    [∀ i, DecidableEq (F.Q i).Marginal] (order : List I)
    (e : ∀ i, Module.Basis (Fin (F.Q i).a) (ZMod p) (F.Q i).X)
    (S : ∀ i, List (F.Q i).Marginal)
    (gen : ∀ i, groupOf (S i) = ⊤) (law : PrimitiveLaw.{u,v,v} p c)
    (cheap : ∀ i, needed c (F.Q i).a ≤ l^2/2)
    (large : ∀ i, 8*(F.Q i).a ≤ l^2/2)

include gen law cheap large

omit [DecidableEq (Equiv.Perm I)] in
theorem locker_exact (i : I) (x : F.act.ker) :
    locker p l (fun j => e i j) (S i) ((F.action i).comp (inclusion (F.inside i))) x = true ↔
    F.each i x ∈ retained (F.Q i) (p^(l^2)) := by
  have a := local_cut (e i) (S i) (gen i) law (F.pos i) (F.irr i) (F.prim i)
    (cheap i) (large i)
  rw [locker,Sims.prepare_exact (degree (e i)) (basis_ok (e i)),a.1]
  rfl

theorem gate_exact (all : ∀ i, i ∈ order) (x : W) :
    gate F order (fun i => (F.Q i).a) (fun i j => e i j) S l x = true ↔
      x ∈ bridge F l := by
  rw [gate,wrap_ok,bridge_mem]
  apply exists_congr
  intro h
  simp only [List.forall_mem_map,all,true_implies]
  exact forall_congr' (fun i => locker_exact F e S gen law cheap large i ⟨x,h⟩)

end QIso.SmallMove


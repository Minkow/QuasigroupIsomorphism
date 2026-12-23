import Quasigroup.SmallMoveScan

/-! Recover the actual residual of a primitive irreducible image from its generators, conditional only on the primitive representation theorem. No decomposition, factor orders or quasisimple subgroups are supplied to the computation. -/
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

omit [DecidableEq Q.X] [DecidableEq Q.Marginal] in
theorem basis_ok : Sims.Base (⊤ : Subgroup Q.Marginal) (List.ofFn fun i => e i) := by
  intro g _ h
  let f (g : Q.Marginal) := g.val.toAddMonoidHom.toZModLinearMap p
  have w : f g = f 1 := by
    apply e.ext
    intro i
    change g • e i = (1 : Q.Marginal) • e i
    rw [h _ (List.mem_ofFn.mpr ⟨i,rfl⟩),one_smul]
  exact Subtype.ext (AddEquiv.ext (fun x => DFunLike.congr_fun w x))

variable (law : PrimitiveLaw.{u,v,w} p c) (pos : 0 < Q.a)
    (i : Q.Irreducible) (a : Primitive Q)
    (cost : needed c Q.a ≤ l^2/2) (floor : 8*Q.a ≤ l^2/2)

include gen law pos i a cost floor

theorem access (large : p^(l^2) < Nat.card Q.Marginal) :
    ∃ N, Access N (pool (space p (fun j => e j)) p (width Q.a l) (fun j => e j) S)
      (p^(l^2/2)) (p^(l^2)) := by
  have h := detected law pos i a cost floor large
  obtain ⟨x,nc,r⟩ := found i a pos cost floor h
  have hp := (Fact.out : p.Prime).pos
  refine ⟨retained Q (p^(l^2/2)),⟨⟨fun y hy g => Cut.normal _ _ g (mem_top _) y hy⟩,
    h.quasi,h.full_cost.trans (Nat.pow_le_pow_right hp (by omega)),h.order,
    h.index.trans (Nat.pow_le_pow_right hp (by omega)),x,?_,nc⟩⟩
  rw [member_pool (fun j => e j) (space_covers e) (basis_ok e) gen]
  exact r

theorem primitive :
    let u := fun j => e j
    let s := width Q.a l
    let L := scan p l u S
    groupOf L = retained Q (p^(l^2)) ∧ L.length ≤ fuel p Q.a ∧
    (deck (space p u) p s u S).length = p^(2*Q.a*s) ∧
    (pool (space p u) p s u S).length ≤ p^(2*Q.a*s) := by
  have size : Nat.card Q.Marginal ≤ p^(Q.a^2) := by
    rw [sq]
    exact Q.slotTrack.order Q.slot_short
  have out := scan_correct e (basis_ok e) gen size (access e S gen law pos i a cost floor)
  exact ⟨out.1,out.2,deck_length (space_length p _) _ _ _,pool_length (space_length p _) _ _ _⟩

end QIso.SmallMove


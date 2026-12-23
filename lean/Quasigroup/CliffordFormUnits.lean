import Quasigroup.CliffordFormRoots

/-! Two differences through a common hyperbolic pair in opposite directions isolate one matrix unit. Its coefficient is arbitrary, including when the symmetry has a nontrivial involution. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

variable {N : Subgroup Q.Marginal}

namespace Embedded
variable (E : Embedded N) {K : Type v} [Field K] [Module K E.U]
open Polar.Symmetry
local notation "Alg" => algebra Q.Marginal.subtype N

open Parabolic Parabolic.Side Signed
variable {E} {O : Polar.Model K E.U} {n : ℕ}
  (C : Polar.Chart O n) [DecidableEq C.I] {i j k : C.I}

variable (s : E.Over K)
  (h : (E.aut s).range = ⁅isometries O,isometries O⁆)
set_option maxHeartbeats 640000

include h in
theorem difference (d e : Side) (a : i ≠ j) (b : k ≠ i) (c : k ≠ j) (x : K) :
    E.operator (fun z => root C d e a x z - z) := by
  have m := in_derived C d e a b c x
  rw [← h] at m
  obtain ⟨g,y⟩ := m
  exact E.displacement (u := root C d e a x) ⟨g,fun z => DFunLike.congr_fun y z⟩

theorem chart_diff (d e : Side) (a : i ≠ j) (x : K) (z : E.U) :
    C.b (root C d e a x z - z) =
      (diff O.s d i e j x (C.b z).1,0) := by
  rw [map_sub,coords]
  exact Prod.ext rfl (sub_self _)

include h in
theorem form_unit (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) (x : K) :
    E.operator (fun z => (x * Signed.row pos k (C.b z).1) • C.b.symm (atom pos j 1,0)) := by
  let w := weight O.s neg 1
  have r := E.product (difference C s h pos pos a b.symm c.symm x)
    (difference C s h (opp pos) neg b a.symm c w)
  obtain ⟨u,v⟩ := r
  refine ⟨u,fun z => (v z).trans (congrArg E.inc (C.b.injective ?_))⟩
  dsimp only
  rw [chart_diff,chart_diff,crossed _ _ _ _ a b c,map_smul,C.b.apply_symm_apply]
  exact Prod.ext (by simp only [w,weight_invol,sign,opp,one_mul,mul_one,Prod.smul_fst,atom_smul])
    (by simp only [Prod.smul_snd,smul_zero])

include h in
theorem form_entry (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) : E.RankOne K := by
  refine ⟨C.b.symm (atom pos j 1,0),fun z => Signed.row pos k (C.b z).1,?_,?_,form_unit C s h a b c⟩
  · intro e
    have f : (atom pos j (1 : K), (0 : C.W)) = 0 := (map_eq_zero_iff _ C.b.symm.injective).mp e
    have v := congrArg (fun y : Parabolic.V C.I K × C.W => Signed.row pos j y.1) f
    exact one_ne_zero (by simpa only [row_self,Prod.fst_zero,map_zero] using v : (1:K) = 0)
  intro x
  exact ⟨C.b.symm (atom pos k x,0),by simp only [C.b.apply_symm_apply,row_self]⟩

omit [DecidableEq C.I] in
include h in
theorem form_rank (a : 9 ≤ finrank K E.U) : E.RankOne K := by
  haveI := E.finite_field K
  let D := Polar.recover O
  have card : 3 ≤ Fintype.card D.I := by
    rw [D.size,Polar.depth]
    omega
  obtain ⟨r⟩ : Nonempty (Fin 3 ↪ D.I) := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_fin])
  exact form_entry D s h (r.injective.ne (show (0 : Fin 3) ≠ 1 by decide))
    (r.injective.ne (show (0 : Fin 3) ≠ 2 by decide))
    (r.injective.ne (show (1 : Fin 3) ≠ 2 by decide))

end Embedded

end QIso.Clifford


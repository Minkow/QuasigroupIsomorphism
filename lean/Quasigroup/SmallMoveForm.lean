import Quasigroup.SmallMoveThin

/-! Use a signed elementary root on two distinct hyperbolic pairs. A third pair puts it in the derived group. Both displacement coordinates work in characteristic two as well. -/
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
variable {E : Embedded N} {K : Type v} [Field K] [Module K E.U]
open Polar.Symmetry
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open Parabolic Parabolic.Side Signed Embedded

theorem root (s : E.Over K) {O : Polar.Model K E.U}
    (h : (E.aut s).range = ⁅isometries O,isometries O⁆)
    (a : 9 ≤ finrank K E.U) : ∃ g, Thin E K g := by
  haveI := E.finite_field K
  let C := Polar.recover O
  have card : 3 ≤ Fintype.card C.I := by rw [C.size,Polar.depth]; omega
  obtain ⟨r⟩ : Nonempty (Fin 3 ↪ C.I) := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_fin])
  let i := r 0
  let j := r 1
  let k := r 2
  have m : i ≠ j := r.injective.ne (by decide)
  have ki : k ≠ i := r.injective.ne (by decide)
  have kj : k ≠ j := r.injective.ne (by decide)
  have t := Embedded.in_derived C pos pos m ki kj 1
  rw [←h] at t
  obtain ⟨g,e⟩ := t
  have eq (z : E.U) : C.b (E.act g z - z) =
      (atom pos i (signal O.s (atom pos j 1) (C.b z).1) +
        atom pos j (Signed.row neg i (C.b z).1),0) := by
    have d : E.act g z = Embedded.root C pos pos m 1 z := DFunLike.congr_fun e z
    rw [d,chart_diff,Signed.diff_apply,sign,opp,one_mul,one_mul]
  refine ⟨g,⟨C.b.symm (atom neg i 1,0),?_⟩,
    fun z => (signal O.s (atom pos j 1) (C.b z).1,Signed.row neg i (C.b z).1),
    fun y => C.b.symm (atom pos i y.1 + atom pos j y.2,0),fun z => ?_⟩
  · intro z
    have u := eq (C.b.symm (atom neg i 1,0))
    rw [z,map_zero,C.b.apply_symm_apply] at u
    have f := congrArg (fun y : Parabolic.V C.I K × C.W => Signed.row pos j y.1) u
    exact zero_ne_one (by simpa only [Prod.fst_zero,map_zero,map_add,row_away _ _ m.symm,
      row_self,zero_add] using f : (0:K) = 1)
  · apply C.b.injective
    rw [eq,C.b.apply_symm_apply]

end QIso.SmallMove


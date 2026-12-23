import Quasigroup.LinearScanRead

/-! A computed split of the linear module supplies an admissible choice with exactly the tested domain. No arbitrary change of basis appears in the algorithm. -/
set_option autoImplicit false
namespace QIso.LinearScan
open Module Trim CyclicField KeySpace FlagScan
universe u v w
open Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,u,u} p} {N : Subgroup Q.Marginal}
    (T : Realization N)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable (h : (T.E.aut T.overK).range = LinearEquiv.det.ker)

include h

theorem realizes {t : ℕ} (rt : t = T.rank)
    (e : T.E.U ≃ₗ[T.K] (Fin (slots t) → T.K) × (Fin (t%4) → T.K)) :
    ∃ C : Choice T, ∀ a, Aligned e (T.E.aut T.overK a) ↔ a ∈ C.S.domain := by
  subst t
  obtain ⟨S,hi,q,a⟩ := Trim.linear e T.faithful_map h
  have price : S.domain.index ≤ Nat.card T.E.U ^ 13 :=
    q.trans (Nat.pow_le_pow_right Nat.card_pos (by omega))
  rw [T.E.size,←pow_mul,←T.volume,Nat.mul_comm] at price
  refine ⟨⟨.linear e,S,hi,price,a⟩,fun g => ?_⟩
  have d : T.E.aut T.overK g ∈ LinearEquiv.det.ker := h.le ⟨g,rfl⟩
  exact (in_image e _ d).trans (inside T.faithful_map (diag e) S a g).symm

variable (D : Data N Q.X) (M : Data.Model D T.E.U T.K T.E.act)
include M

theorem correct :
    ∃ C : Choice T, ∀ g, (build D).test g = true ↔ g ∈ C.S.domain := by
  obtain ⟨C,a⟩ := realizes T h ((dim_eq D M).trans M.rank) (splitBasis D M)
  exact ⟨C,fun g => (reads D M g (T.E.aut T.overK g) (fun _ => rfl)).trans (a g)⟩

end QIso.LinearScan


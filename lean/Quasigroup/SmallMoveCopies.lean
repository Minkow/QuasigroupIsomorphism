import Quasigroup.SmallMoveForm
import Quasigroup.SmallMoveLinear

/-! A matrix with displacement of dimension at most two over the field of definition moves at most twice the degree times the multiplicity over the prime field. This argument does not require the decomposition as input data. -/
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

def moved {X : Type v} [AddCommGroup X] (g : AddAut X) :=
  Set.range fun x => g x - x

theorem via {X : Type v} [AddCommGroup X] {g : AddAut X} {Y : Type w} [Finite Y]
    (f : X → Y) (h : Y → X) (eq : ∀ x, g x - x = h (f x)) :
    Nat.card (moved g) ≤ Nat.card Y := by
  have l : moved g ⊆ Set.range h := by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,(eq x).symm⟩
  haveI : Finite (Set.range h) := Set.finite_range _
  exact (Nat.card_le_card_of_injective _ (Set.inclusion_injective l)).trans
    (Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := h)))

variable (T : Realization N)

theorem many : Nat.card T.E.U = p^(T.degree*T.rank) := by rw [T.volume,T.E.size]

theorem thin_root [N.Normal] (i : Q.Irreducible) (a : Primitive Q) (big : 9 ≤ T.rank) :
    ∃ g : N, g ∉ center N ∧ Thin T.E T.K g := by
  have existsRoot : ∃ g, Thin T.E T.K g := by
    rcases T.kind with h|⟨O,h⟩
    · exact special T.overK h ((by decide : 2 ≤ 9).trans big)
    · exact root T.overK h big
  obtain ⟨g,r⟩ := existsRoot
  refine ⟨g,noncentral i a (T.rank_one big) ?_ r,r⟩
  rw [Nat.card_prod,T.field_size,many,←pow_add]
  exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by nlinarith [T.positive])

variable {n : ℕ} (b : Q.X ≃ₗ[ZMod p] (Fin n → T.E.U))
    (act : ∀ g x j, b (action N g x) j = T.E.act g (b x j))

include b in
theorem copy_dimension : Q.a = T.degree*T.rank*n := by
  have h : p^Q.a = Nat.card Q.X := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  rw [Nat.card_congr b.toEquiv,Nat.card_fun,Nat.card_fin,many,←pow_mul] at h
  exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) h

include act in
theorem moved_copies {g : N} (h : Thin T.E T.K g) :
    Nat.card (moved (Q.Marginal.subtype g.val)) ≤ p^(2*T.degree*n) := by
  obtain ⟨_,f,u,e⟩ := h
  have cap : Nat.card (Fin n → T.K × T.K) = p^(2*T.degree*n) := by
    rw [Nat.card_fun,Nat.card_fin,Nat.card_prod,T.field_size,←pow_add,two_mul,←pow_mul]
  rw [←cap]
  refine via (fun x j => f (b x j)) (fun y => b.symm (fun j => u (y j))) ?_
  intro x
  apply b.injective
  rw [map_sub,b.apply_symm_apply]
  ext1 j
  change b (action N g x) j - b x j = u (f (b x j))
  rw [act,e]

end QIso.SmallMove


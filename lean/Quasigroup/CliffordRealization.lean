import Quasigroup.CliffordClassical

/-! Assembly of the retained representation, including the precise isometry group and the exact field-degree budget. -/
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

structure Realization (N : Subgroup Q.Marginal) where
  E : Embedded N
  K : Type v
  [field : Field K]
  [space : Module K E.U]
  overK : E.Over K
  faithful : Function.Injective E.act
  kind : E.classical overK

attribute [instance] Realization.field Realization.space

theorem Live.realize (h : Live Q m) (pos : 0 < Q.a) (cap : Q.a ≤ d)
    (low : p^(needed c d) ≤ m) (i : Q.Irreducible) (a : Primitive Q) :
    Nonempty (Realization (retained Q m)) := by
  obtain ⟨E,u⟩ := witness h.constituent
  rcases u with ⟨K,F,M,s,w⟩|⟨K,F,M,_,B,q,s,v,j,t,w⟩|u
  · exact ⟨⟨E,K,s,E.faithful i a,Or.inl (Embedded.exact_linear h.quasi s w)⟩⟩
  · have one : 1 ≤ m := (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos).trans low
    haveI : Nontrivial (retained Q m) := Finite.one_lt_card_iff_nontrivial.mp
      (one.trans_lt h.order)
    have r : ∃ O : Polar.Model K E.U, O.B = B ∧ O.q = q := by
      rcases t with rfl|⟨l,b⟩
      · exact ⟨Polar.Symmetry.ordinary B (E.balanced i a B v),rfl,rfl⟩
      exact ⟨Polar.Symmetry.refined B q l b,rfl,rfl⟩
    obtain ⟨O,rfl,rfl⟩ := r
    exact ⟨⟨E,K,s,E.faithful i a,Or.inr ⟨O,Embedded.exact_form h.quasi s O v j w⟩⟩⟩
  exact (h.no_alt pos cap low i a E u).elim

namespace Realization
variable (T : Realization N)

instance finite : Finite T.K := T.E.finite_field T.K
instance char : CharP T.K p := T.E.char_field T.K

def degree := (T.E.degree T.K).choose
def rank := finrank T.K T.E.U

theorem positive : 0 < T.degree := (T.E.degree T.K).choose_spec.1
theorem field_size : Nat.card T.K = p^T.degree := (T.E.degree T.K).choose_spec.2.1
theorem volume : T.degree * T.rank = finrank (ZMod p) T.E.U := (T.E.degree T.K).choose_spec.2.2
theorem small : T.degree * T.rank ≤ Q.a := T.volume.le.trans T.E.dimension

theorem order : Nat.card N ≤ p^((T.degree*T.rank)*T.rank) := by
  rw [T.volume]
  exact T.E.count T.overK T.faithful

theorem price : Nat.card N ≤ p^(Q.a*T.rank) :=
  T.order.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_right _ T.small))

theorem faithful_map : Function.Injective (T.E.aut T.overK) := by
  intro a b e
  exact T.faithful (AddEquiv.ext fun x => DFunLike.congr_fun e x)

end Realization

end QIso.Clifford


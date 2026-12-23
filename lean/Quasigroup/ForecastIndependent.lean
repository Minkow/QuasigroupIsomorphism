import Quasigroup.ForecastStep
import Quasigroup.ClusterObservables

/-! The rank test has an executable witness list. Membership is tested directly over the prime field, without assuming a basis extraction procedure. -/
set_option autoImplicit false
namespace QIso.Forecast
open Finset Energy
universe u v w s t i j
variable {X : Type s} {Y : Type t} [AddCommGroup X] [AddCommGroup Y]
  {p : ℕ} [Fact (Nat.Prime p)] [Module (ZMod p) X] [Module (ZMod p) Y]
  {S : Finset X} {U : Finset Y} {m : ℕ}

def free (p : ℕ) [Fact (Nat.Prime p)] [Module (ZMod p) X] [DecidableEq X]
    (x : Fin m → X) :=
  decide (∀ c : Fin m → ZMod p, (∑ i, c i • x i) = 0 → c = 0)

theorem independent_test [DecidableEq X] (x : Fin m → X) :
    free p x = true ↔ LinearIndependent (ZMod p) x := by
  rw [free,decide_eq_true_eq,Fintype.linearIndependent_iff]
  exact ⟨fun h c e i => congrFun (h c e) i,fun h c e => funext (h c e)⟩

def tuples (p : ℕ) [Fact (Nat.Prime p)] [Module (ZMod p) X] [DecidableEq X]
    (S : Finset X) (m : ℕ) :=
  (Fintype.piFinset (fun _ : Fin m => S)).filter (fun x => free p x = true)

theorem tuple_count [DecidableEq X] :
    (tuples p S m).card ≤ S.card^m := by
  apply (card_filter_le _ _).trans_eq
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]

theorem tuple [DecidableEq X] {x : Fin m → X} :
    x ∈ tuples p S m ↔ (∀ i, x i ∈ S) ∧ LinearIndependent (ZMod p) x := by
  rw [tuples,mem_filter,Fintype.mem_piFinset,independent_test]

theorem move_tuple [DecidableEq X] [DecidableEq Y] (e : X ≃+ Y) (c : carries e.toEquiv S U)
    {x : Fin m → X} (v : x ∈ tuples p S m) : e ∘ x ∈ tuples p U m :=
  tuple.mpr ⟨fun i => (c _).mpr ((tuple.mp v).1 i),Numbering.eval_move e (tuple.mp v).2⟩

theorem found [DecidableEq X]
    (h : m ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) (S : Set X))) :
    (tuples p S m).Nonempty := by
  obtain ⟨B,u,v,w⟩ := exists_linearIndependent (ZMod p) (S : Set X)
  letI : Fintype B := (S.finite_toSet.subset u).fintype
  have z := finrank_span_eq_card w
  rw [Subtype.range_coe,v] at z
  let e : Fin m ↪ B := (Fin.castLEEmb (h.trans_eq z)).trans (Fintype.equivFin B).symm.toEmbedding
  exact ⟨_,tuple.mpr ⟨fun i => u (e i).property,w.comp e e.injective⟩⟩

end QIso.Forecast


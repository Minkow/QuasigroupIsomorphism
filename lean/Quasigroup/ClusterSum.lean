import Quasigroup.ClusterPack

/-! A whole path of small differences in a d-dimensional parameter space costs at most d of its steps in the rank metric. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  [Fintype X]
variable {K : Type s} [Field K] [Module K Y] {R d r : ℕ} {A : Finset (X →+ Y)}
  {B : Fin d → X →+ Y}

theorem sum_volume {I : Type w} (S : Finset I) (f : I → X →+ Y) :
    volume (∑ i ∈ S, f i) ≤ ∏ i ∈ S, volume (f i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,zero,prod_empty]
  | @insert i S h ih =>
    rw [sum_insert h,prod_insert h]
    exact (add (f i) _).trans (Nat.mul_le_mul_left _ ih)

theorem combo_bound {I : Type w} [Fintype I] (B : I → X →+ Y) (a : I → K)
    (bound : ∀ i, volume (B i) ≤ R) :
    volume (combo K B a) ≤ R^Fintype.card I := by
  rw [combo,Fintype.linearCombination_apply]
  refine (sum_volume _ _).trans ?_
  calc
    _ ≤ ∏ _ : I, R := prod_le_prod' (fun i _ => (multiple _ _).trans (bound i))
    _ = _ := by rw [prod_const,card_univ]

variable [Fintype K]

theorem span_bound (L : (Fin d → K) →ₗ[K] (X →+ Y)) {S : Set (Fin d → K)}
    (pos : 0 < R) (bound : ∀ v ∈ S, volume (L v) ≤ R)
    {x : Fin d → K} (hx : x ∈ Submodule.span K S) :
    volume (L x) ≤ R^d := by
  obtain ⟨U,sub,gen,ind⟩ := exists_linearIndependent K S
  have e := ind.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_fin] at e
  have hU : Set.range (Subtype.val : U → (Fin d → K)) = U := Subtype.range_coe_subtype
  rw [← gen,← hU,← Fintype.range_linearCombination] at hx
  obtain ⟨a,rfl⟩ := hx
  rw [Fintype.linearCombination_apply,map_sum]
  simp only [map_smul]
  apply le_trans _ (Nat.pow_le_pow_right pos e)
  exact combo_bound (fun v : U => L v) a (fun v => bound v (sub v.property))

end QIso.Cluster


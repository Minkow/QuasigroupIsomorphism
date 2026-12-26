import Supplement.Recognition.IndexStep
import Supplement.Recognition.Chart
import Supplement.Recognition.PolarLocal

/-!
# Strict index bounds for higher-dimensional singular spaces

After the first vector, one or two relative indices pay for
all vectors of the preserved space. The zero vector cannot be in
the first orbit. This gives strictness also in dimension ten for a
maximal singular space of dimension five.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Isometry Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U W : Submodule K V} {x y : V}

variable [Finite V] [Finite K] (hi : 9 ≤ finrank K V)
  {A : Subgroup (Derived O)}

omit [Finite K] in
theorem index_positive (A : Subgroup (Derived O)) (W : Submodule K V) :
    0 < A.relIndex (fixing (Derived O) W) := by
  letI := Implementer.finiteLinear K V
  unfold Subgroup.relIndex
  exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite

include hi

theorem after_one (s : Preserves A U) (t : Totally O U) (d : 1 < finrank K U)
    (l : W ≤ U) (r : finrank K W ≤ 1) : Nat.card U ≤ A.relIndex (fixing (Derived O) W) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := K) (V := U)]
  have a := t.small
  obtain ⟨y,m,k⟩ := larger l (r.trans_lt d)
  have b := index_step hi s t l (by omega) m k
  let D := W ⊔ K ∙ y
  have i : D ≤ U := sup_le l ((span_singleton_le_iff_mem y U).mpr m)
  have j : finrank K D ≤ 2 := (grow W y).trans (by omega)
  have p : 0 < Nat.card K := Nat.card_pos
  by_cases h : finrank K U ≤ 2
  · exact (Nat.pow_le_pow_right p (by omega)).trans
      ((Nat.le_mul_of_pos_left _ (index_positive A D)).trans b)
  obtain ⟨z,q,w⟩ := larger i (by omega)
  have c := index_step hi s t i j q w
  have e := (Nat.le_mul_of_pos_left _ (index_positive A (D ⊔ K ∙ z))).trans c
  have v := (Nat.mul_le_mul_right _ e).trans b
  rw [←pow_add] at v
  exact (Nat.pow_le_pow_right p (by omega)).trans v

theorem higher_index (s : Preserves A U) (t : Totally O U) (d : 1 < finrank K U) :
    Nat.card (PolarPoint O) < A.index := by
  have u : U ≠ ⊥ := fun e => by rw [e,finrank_bot] at d; omega
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u
  have l := (span_singleton_le_iff_mem x U).mpr m
  have lower := after_one hi s t d l (size_line K x)
  have bound : Nat.card (PolarPoint O) ≤ Nat.card (images (⊤ : Subgroup (Derived O)) x) := by
    have hit (X : PolarPoint O) : X.vec ∈ images (⊤ : Subgroup (Derived O)) x := by
      obtain ⟨g,e⟩ := sing_one hi n X.nz (t.singular m) X.good
      obtain ⟨a,b,_⟩ := mimic_two O hi g x 0
      exact ⟨⟨a,Subgroup.mem_top _⟩,b.trans e⟩
    exact Nat.card_le_card_of_injective (fun X => ⟨X.vec,hit X⟩)
      (fun _ _ e => Point.vec_injective (congrArg Subtype.val e))
  have upper := restricted s (show (⊥ : Submodule K V) ≤ U from bot_le) m (by rwa [mem_bot])
  have e := fixing_index A ⊥ x
  rw [fixing_zero,inf_top_eq] at upper
  rw [fixing_zero,bot_sup_eq,inf_top_eq,Subgroup.relIndex_top_right] at e
  have r : Nat.card (images A x) < Nat.card U :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right Nat.card_pos) upper
  have pos : 0 < A.index := by
    letI := Implementer.finiteLinear K V
    exact Nat.pos_of_ne_zero A.index_ne_zero_of_finite
  have k := (Nat.mul_le_mul lower bound).trans_eq e
  exact Nat.lt_of_mul_lt_mul_left (k.trans_lt (Nat.mul_lt_mul_of_pos_right r pos))

end QIso.Supplement.Recognition

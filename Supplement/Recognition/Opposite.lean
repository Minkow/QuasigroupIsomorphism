import Supplement.Recognition.Width

/-!
# Counting nonperpendicular points

The normalized chart has one copy of the admissible parameter set
over every vector of the perpendicular complement. Its fibre need
not be a vector space over the matrix field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

abbrev Opposite (X : PolarPoint O) := {Y // ¬ Orth Y X}
abbrev UnitVectors (O : Model K V) (x : V) := {v : V // Singular O v ∧ O.B v x = 1}

theorem opposite_card (X : PolarPoint O) {x : V} (n : x ≠ 0) (m : x ∈ X.line) :
    Nat.card (Opposite X) = Nat.card (UnitVectors O x) := by
  have nz (t : UnitVectors O x) : t.val ≠ 0 :=
    fun e => one_ne_zero (t.property.2.symm.trans (by rw [e]; simp))
  let j (t : UnitVectors O x) : PolarPoint O := Point.ofVec K (nz t) t.property.1
  have mem (t : UnitVectors O x) : t.val ∈ (j t).line := Point.ofVec_mem K _ _
  let f (t : UnitVectors O x) : Opposite X :=
    ⟨j t,fun h => one_ne_zero (t.property.2.symm.trans ((orth_rep (nz t) n (mem t) m).mp h))⟩
  have i : Function.Injective f := by
    intro a b e
    obtain ⟨c,_,k⟩ := (j a).transfer (j b) (nz a) (nz b) (mem a) (mem b) (congrArg Subtype.val e)
    have l := a.property.2
    rw [k,O.B.scale_left,b.property.2,mul_one,←map_one O.B.σ] at l
    rw [O.B.σ.injective l,one_smul] at k
    exact Subtype.ext k
  have s : Function.Surjective f := by
    rintro ⟨Y,h⟩
    have t := mt (orth_rep Y.nz n Y.mem m).mpr h
    let c := O.B.σ.symm (O.B Y.vec x)⁻¹
    have e : O.B (c • Y.vec) x = 1 := by
      rw [O.B.scale_left,show O.B.σ c = _ from O.B.σ.apply_symm_apply _,inv_mul_cancel₀ t]
    let v : UnitVectors O x := ⟨_,Y.good.scale c,e⟩
    exact ⟨v,Subtype.ext ((j v).same Y (nz v) (mem v) (Y.line.smul_mem c Y.mem))⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨i,s⟩)).symm

abbrev Rest (P : Pair O) := perp O.B (plane K P.u P.v)

theorem rest_u (P : Pair O) (z : Rest P) : O.B z.val P.u = 0 := z.property _ (plane_L K _ _)
theorem rest_v (P : Pair O) (z : Rest P) : O.B z.val P.v = 0 := z.property _ (plane_R K _ _)

theorem chart_decompose (P : Pair O) {v : V} (e : O.B v P.u = 1) :
    ∃ z : Rest P, ∃ a : K, chart P z.val a = v := by
  let a := O.B P.v v
  let z := v - (P.v + a • P.u)
  have h : z ∈ Rest P := by
    apply perp_plane
    · unfold z
      rw [O.B.sub_left,e,O.B.add_left,P.vu,O.B.scale_left,P.uu,
        mul_zero,add_zero,sub_self]
    apply O.B.flip_zero
    unfold z a
    rw [O.B.sub_right,O.B.add,P.vv,O.B.scale,P.vu,mul_one,zero_add,sub_self]
  exact ⟨⟨z,h⟩,a,sub_add_cancel _ _⟩

theorem chart_shift (P : Pair O) (z : Rest P) {c : K} (s : Singular O (chart P z.val c))
    (a : K) : Singular O (chart P z.val (c+a)) ↔ Admissible O a := by
  have e : chart P z.val (c+a) = chart P z.val c + a • P.u := by
    rw [chart,chart,add_smul,add_assoc,add_assoc]
  rw [e]
  exact admissible_iff ⟨P.uu,P.qu⟩ s (chart_unit P (rest_u P z) c) a

theorem unit_count (P : Pair O) :
    Nat.card (UnitVectors O P.u) = Nat.card (Rest P) * width O := by
  choose c hc using fun z : Rest P => chart_exists P (rest_u P z) (rest_v P z)
  let j (x : Rest P × Parameters O) : UnitVectors O P.u :=
    ⟨chart P x.1.val (c x.1 + x.2.val),
      (chart_shift P x.1 (hc x.1) _).mpr x.2.property,chart_unit P (rest_u P x.1) _⟩
  have i : Function.Injective j := by
    rintro ⟨z,a⟩ ⟨w,b⟩ h
    obtain ⟨l,k⟩ := chart_unique P (rest_v P z) (rest_v P w)
      (a := c z + a.val) (b := c w + b.val) (congrArg Subtype.val h)
    have e : z = w := Subtype.ext l
    subst w
    exact Prod.ext rfl (Subtype.ext (add_left_cancel k))
  have s : Function.Surjective j := by
    rintro ⟨v,q,e⟩
    obtain ⟨z,a,rfl⟩ := chart_decompose P e
    have t : Admissible O (a - c z) := (chart_shift P z (hc z) _).mp (by rwa [add_sub_cancel])
    refine ⟨(z,⟨_,t⟩),Subtype.ext ?_⟩
    change chart P z.val (c z + (a - c z)) = _
    rw [add_sub_cancel]
  rw [width,←Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective j ⟨i,s⟩)).symm

theorem rest_rank [Finite V] [Finite K] (P : Pair O) :
    finrank K (Rest P) = finrank K V - 2 := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have n : P.v ∉ (K ∙ P.u : Submodule K V) := by
    intro m
    obtain ⟨a,t⟩ := mem_span_singleton.mp m
    have k := P.vu
    rw [←t,O.B.scale_left,P.uu,mul_zero] at k
    exact zero_ne_one k
  have h : (K ∙ P.u : Submodule K V) < plane K P.u P.v :=
    lt_of_le_not_ge le_sup_left (fun r => n (r (plane_R K _ _)))
  have l := Submodule.finrank_lt_finrank_of_lt h
  rw [finrank_span_singleton (pair_nz P).1] at l
  have r := plane_size K P.u P.v
  have t : finrank K (plane K P.u P.v) + finrank K (Rest P) = finrank K V :=
    codimension O.B _
  omega

theorem opposite_formula [Finite V] [Finite K] (X : PolarPoint O) :
    Nat.card (Opposite X) = Nat.card K ^ (finrank K V - 2) * width O := by
  obtain ⟨Y,h⟩ := opposite X
  obtain ⟨P,a,_⟩ := normalized h
  letI : FiniteDimensional K (Rest P) := Module.Finite.of_finite
  rw [opposite_card X (pair_nz P).1 a,unit_count P,
    Module.natCard_eq_pow_finrank (K := K) (V := Rest P),rest_rank]

theorem Collineation.dim {L W : Type w} [Field L] [AddCommGroup W] [Module L W] {D : Model L W}
    [Finite K] [Finite V] [Finite L] [Finite W] (hi : 17 ≤ finrank K V) (hj : 17 ≤ finrank L W)
    {f : PolarPoint O ≃ PolarPoint D} (h : Collineation f) : finrank K V = finrank L W := by
  obtain ⟨X⟩ := has_points hi O
  have e : Nat.card (Opposite X) = Nat.card (Opposite (f X)) :=
    Nat.card_congr (f.subtypeEquiv fun Y => not_congr (h Y X))
  rw [opposite_formula,opposite_formula,←h.field hi hj,←h.width_eq hi hj] at e
  have t := Nat.pow_right_injective Finite.one_lt_card (Nat.mul_right_cancel (width_pos O) e)
  omega

end QIso.Supplement.Recognition

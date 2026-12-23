import Quasigroup.ThinningChange

/-! Only cardinality is needed in the unary argument. A set with at least p to the c points contains c independent members. The list charge works at any real density threshold. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Thinning
open Finset Energy Forecast
universe u v w t
variable {X : Type u} {Y : Type v} [AddCommGroup X] [AddCommGroup Y]
  {p : ℕ} [Fact (Nat.Prime p)] [Module (ZMod p) X] [Module (ZMod p) Y]
  {d W l k m : ℕ} {η : ℝ} {S : Finset X}

def Images (p d : ℕ) [Fact (Nat.Prime p)] [Module (ZMod p) X] [Module (ZMod p) Y]
    (η : ℝ) (R : X ≃+ Y → Prop) :=
  ∃ (c : ℕ) (x : Fin c → X) (L : Finset (Fin c → Y)),
    1 ≤ c ∧ (c:ℝ) ≤ η*d ∧ LinearIndependent (ZMod p) x ∧
    num L ≤ (2:ℝ)^(2*η*d*c) ∧ (∀ y ∈ L, LinearIndependent (ZMod p) y) ∧
    ∀ e, R e → e ∘ x ∈ L

theorem restrict {R U : X ≃+ Y → Prop} (h : Images p d η R) (v : ∀ e, U e → R e) :
    Images p d η U := by
  obtain ⟨c,x,L,j,k,a,b,f,g⟩ := h
  exact ⟨c,x,L,j,k,a,b,f,fun e t => g e (v e t)⟩

theorem many [Finite X] (h : p^m ≤ S.card) :
    m ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) (S : Set X)) := by
  let U := Submodule.span (ZMod p) (S : Set X)
  have n : S.card ≤ Nat.card U := by
    let f : S → U := fun x => ⟨x.val,Submodule.subset_span x.property⟩
    have y : Function.Injective f := fun _ _ e => by
      have z := congrArg Subtype.val e
      exact Subtype.ext z
    simpa only [Nat.card_eq_fintype_card (α := ↥S),Fintype.card_coe] using Nat.card_le_card_of_injective f y
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card] at n
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp (h.trans n)

theorem tuple_price {a b : ℕ} (inv : 1 ≤ η*W) (old : a ≤ 2^(d*l))
    (few : (b:ℝ) ≤ 2^(η*d)) :
    ((a*b^(W*l):ℕ):ℝ) ≤ 2^(2*η*d*(W*l:ℕ)) := by
  have u : (a:ℝ) ≤ 2^(d*l) := by exact_mod_cast old
  rw [Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul u (pow_le_pow_left₀ (by positivity) few (W*l))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_natCast,← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [mul_le_mul_of_nonneg_left inv (show 0 ≤ (d:ℝ)*l by positivity)]

def Related {J : Type w} (H : Finset J) (S : Finset X) (D : J → Finset Y) (e : X ≃+ Y) :=
  ∃ j ∈ H, carries e.toEquiv S (D j)

theorem short [Finite X] {J : Type w} (H : Finset J) (D : J → Finset Y)
    (inv : 1 ≤ η*W) (w : 0 < W) (v : 1 ≤ l)
    (fit : (l+1)*W^10 ≤ d) (old : H.card ≤ 2^(d*l))
    (few : num S ≤ 2^(η*d)) (big : p^(W*l) ≤ S.card) :
    Images p d η (Related H S D) := by
  obtain ⟨x,hx⟩ := Forecast.found (many big)
  obtain ⟨pos,le⟩ := temp_length inv w v fit
  refine ⟨W*l,x,proposals p H D S.card (W*l),pos,le,(tuple.mp hx).2,?_,
    fun _ h => proposals_indep H D h,?_⟩
  · exact (Nat.cast_le.mpr (proposals_count H D)).trans (tuple_price inv old few)
  rintro e ⟨j,u,m⟩
  exact proposals_hit H D hx u e m

end QIso.Thinning


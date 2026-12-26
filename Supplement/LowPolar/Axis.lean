import Supplement.LowPolar.Split
import Supplement.PolarPair.Levi

/-!
# A fixed-field diagonal on a single hyperbolic plane

The exchange includes the symmetry scalar. Its commutator
with a diagonal gives the square of the diagonal, including
when the model carries a quadratic marking.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

open Subgroup Overlap
variable {O : Model K V}
variable (P : Pair O)

def extend (A : (K × K) ≃ₗ[K] (K × K)) : V ≃ₗ[K] V :=
  (P.part.split.symm.trans (A.prodCongr (LinearEquiv.refl _ _))).trans P.part.split

theorem evaluate (A : (K × K) ≃ₗ[K] (K × K)) (w : K × K) (z : P.part.rest) :
    extend P A (P.part.split (w,z)) = P.part.split (A w,z) := by
  simp [extend]

theorem isometry (A : (K × K) ≃ₗ[K] (K × K))
    (b : ∀ x y, Pair.plane O.s (A x) (A y) = Pair.plane O.s x y)
    (q : O.marked = true → ∀ x, (A x).1 * (A x).2 = x.1*x.2) :
    extend P A ∈ fullGroup O := by
  constructor
  · intro x y
    obtain ⟨⟨a,u⟩,rfl⟩ := P.part.split.surjective x
    obtain ⟨⟨d,v⟩,rfl⟩ := P.part.split.surjective y
    rw [evaluate,evaluate,P.part.separate,P.part.separate,b]
  intro x
  obtain ⟨⟨a,u⟩,rfl⟩ := P.part.split.surjective x
  cases t : O.marked with
  | true => rw [evaluate,P.split_q t,P.split_q t,q t]
  | false => rw [(O.plain t).1]; rfl

def scale (a : Kˣ) : (K × K) ≃ₗ[K] (K × K) :=
  (LinearEquiv.smulOfUnit a).prodCongr (LinearEquiv.smulOfUnit a⁻¹)

theorem scale_apply (a : Kˣ) (w : K × K) : scale a w = (a*w.1,(a⁻¹ : Kˣ)*w.2) := rfl

def axis : Kˣ →* (V ≃ₗ[K] V) where
  toFun a := extend P (scale a)
  map_one' := by
    ext x
    obtain ⟨⟨a,u⟩,rfl⟩ := P.part.split.surjective x
    rw [evaluate,scale_apply]
    simp
  map_mul' a b := by
    ext x
    obtain ⟨⟨w,u⟩,rfl⟩ := P.part.split.surjective x
    rw [LinearEquiv.mul_apply,evaluate,evaluate,evaluate,scale_apply,scale_apply,scale_apply]
    simp only [Units.val_mul,mul_inv_rev]
    congr 3 <;> ring

theorem preserve (a : Kˣ) (h : O.s.σ a = (a : K)) : axis P a ∈ fullGroup O := by
  apply isometry
  · intro x y
    simp only [scale_apply,Pair.plane,Units.val_inv_eq_inv_val,map_mul,map_inv₀,h]
    field_simp
  intro _ x
  simp only [scale_apply,Units.val_inv_eq_inv_val]
  field_simp

def exchange (O : Model K V) : (K × K) ≃ₗ[K] (K × K) :=
  (LinearEquiv.prodComm K K K).trans
    ((LinearEquiv.smulOfUnit (Units.mk0 (-O.s.η) (neg_ne_zero.mpr (PolarPair.eta_ne O)))).prodCongr
      (LinearEquiv.refl K K))

theorem exchange_apply (O : Model K V) (w : K × K) :
    exchange O w = (-O.s.η * w.2,w.1) := rfl

theorem swap_mem : extend P (exchange O) ∈ fullGroup O := by
  apply isometry
  · intro x y
    simp only [exchange_apply,Pair.plane,map_mul,map_neg]
    linear_combination y.1 * O.s.σ x.2 * O.s.norm
  intro h x
  rw [exchange_apply,(O.extra h).1.eta]
  ring

theorem derived (a : Kˣ) (h : O.s.σ a = (a : K)) :
    axis P (a^2) ∈ Recognition.Derived O := by
  have k : axis P a * extend P (exchange O) = extend P (exchange O) * axis P a⁻¹ := by
    ext x
    obtain ⟨⟨w,u⟩,rfl⟩ := P.part.split.surjective x
    rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply]
    change extend P (scale a) _ = extend P (exchange O) (extend P (scale a⁻¹) _)
    rw [evaluate,evaluate,evaluate,evaluate,exchange_apply,scale_apply,scale_apply,
      exchange_apply,inv_inv]
    simp only [mul_left_comm]
  have t := Subgroup.commutator_mem_commutator (preserve P a h) (swap_mem P)
  rw [commutatorElement_def,←map_inv,mul_assoc (axis P a),←k,
    ←mul_assoc,mul_inv_cancel_right,←map_mul,←sq] at t
  exact t

end QIso.Supplement.LowPolar
